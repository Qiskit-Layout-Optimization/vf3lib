/**
 * @file   ObjectiveMatchingEngine.hpp
 * @brief  Matching engine that searches for a minimum-cost matching.
 */

#ifndef OBJECTIVE_MATCHING_ENGINE_HPP
#define OBJECTIVE_MATCHING_ENGINE_HPP

#include <algorithm>
#include <cstdint>
#include <functional>
#include <limits>
#include <stdexcept>
#include <utility>
#include <vector>

#include "ARGraph.hpp"
#include "MatchingEngine.hpp"

namespace vflib
{
	/**
	* @struct MatchingObjective
	* @brief Additive objective for finding a minimum-cost matching.
	* @details Costs must be non-negative: a partial matching is pruned as soon as its accumulated
	*	cost is not strictly lower than the best cost known so far. Unset callbacks mean "zero" for
	*	costs and "always allowed" for tests. Mirrors gss::HomomorphismObjective, except that the
	*	pair callbacks are only evaluated for pattern nodes joined by an edge.
	*/
	struct MatchingObjective
	{
		/** Cost of assigning a pattern node to a target node: (p, t). */
		std::function<double(nodeID_t, nodeID_t)> vertex_cost;

		/** Cost of the assignments (p -> t) and (q -> u), as (p, q, t, u). Evaluated once for each
		*	unordered pair of adjacent pattern nodes, when the second one is assigned. */
		std::function<double(nodeID_t, nodeID_t, nodeID_t, nodeID_t)> pair_cost;

		/** Extra feasibility tests, evaluated before the corresponding cost. */
		std::function<bool(nodeID_t, nodeID_t)> vertex_allowed;
		std::function<bool(nodeID_t, nodeID_t, nodeID_t, nodeID_t)> pair_allowed;

		/** If has_initial_upper_bound is set, only matchings strictly cheaper than
		*	initial_upper_bound are accepted. Otherwise the first complete matching is accepted
		*	whatever its cost (even +inf), and later ones only if strictly cheaper. */
		double initial_upper_bound = 0.0;
		bool has_initial_upper_bound = false;

		/** Try the candidates of each pattern node in increasing order of immediate cost. */
		bool order_values_by_cost = false;

		/** Bounds on the number of matching extensions, before and after the first accepted
		*	matching. The count is cumulative over the whole search. Negative means unlimited. */
		int64_t first_solution_call_limit = -1;
		int64_t after_solution_call_limit = -1;

		/** Maximum number of improving matchings accepted. Zero means unlimited. */
		int64_t max_solution_trials = 0;
	};

	/**
	* @class ObjectiveMatchingEngine
	* @brief Depth-first branch and bound over the state space of a (sequential) VFState.
	* @details The VFState provides the node ordering, the candidates and the structural
	*	feasibility checks; the engine adds costs, semantic checks and search limits.
	*/
	template <typename VFState>
	class ObjectiveMatchingEngine
	{
	private:
		const MatchingObjective& objective;
		std::vector<std::vector<nodeID_t> > neighbors;	//Adjacent pattern nodes, both directions
		std::vector<nodeID_t> assignment;	//Target node of each pattern node
		MatchingSolution best;
		double best_cost;
		int64_t calls;
		int64_t trials;
		bool found;

		/** True if a (partial) matching of this cost can still be accepted. Costs never decrease
		*	along a branch, so this is also the pruning test. */
		bool Improves(double cost) const
		{
			return !(found || objective.has_initial_upper_bound) || cost < best_cost;
		}

		/** Cost of adding the pair, or false if a semantic check rejects it. */
		bool ExtensionCost(nodeID_t p, nodeID_t t, double& cost) const
		{
			if (objective.vertex_allowed && !objective.vertex_allowed(p, t))
				return false;
			cost = objective.vertex_cost ? objective.vertex_cost(p, t) : 0.0;

			for (size_t i = 0; i < neighbors[p].size(); i++)
			{
				nodeID_t q = neighbors[p][i];
				nodeID_t u = assignment[q];
				if (u == NULL_NODE)
					continue;
				if (objective.pair_allowed && !objective.pair_allowed(p, q, t, u))
					return false;
				if (objective.pair_cost)
					cost += objective.pair_cost(p, q, t, u);
			}

			if (!(cost >= 0.0))
				throw std::invalid_argument("Matching objective costs must be non-negative and not NaN");
			return true;
		}

		/** Counts an extension. As in Qiskit's VF2, the one reaching the limit is not entered. */
		bool CallLimitReached()
		{
			calls++;
			int64_t limit = found ? objective.after_solution_call_limit
				: objective.first_solution_call_limit;
			return limit >= 0 && calls >= limit;
		}

		/** Returns true if the whole search must stop. */
		bool Search(VFState& s, double cost)
		{
			if (s.IsGoal())
			{
				best.clear();
				for (nodeID_t p = 0; p < assignment.size(); p++)
					best.push_back(std::make_pair(p, assignment[p]));
				best_cost = cost;
				found = true;
				trials++;
				return objective.max_solution_trials > 0 && trials >= objective.max_solution_trials;
			}

			if (s.IsDead())
				return false;

			std::vector<std::pair<double, nodeID_t> > candidates;
			nodeID_t n1 = NULL_NODE, n2 = NULL_NODE;
			while (s.NextPair(&n1, &n2, n1, n2))
			{
				double extension;
				if (s.IsFeasiblePair(n1, n2) && ExtensionCost(n1, n2, extension)
					&& Improves(cost + extension))
					candidates.push_back(std::make_pair(extension, n2));
			}

			if (objective.order_values_by_cost)
				std::stable_sort(candidates.begin(), candidates.end(),
					[](const std::pair<double, nodeID_t>& a, const std::pair<double, nodeID_t>& b)
					{ return a.first < b.first; });

			for (size_t i = 0; i < candidates.size(); i++)
			{
				//The bound may have been tightened by a previous candidate
				double new_cost = cost + candidates[i].first;
				if (!Improves(new_cost))
					continue;
				if (CallLimitReached())
					return true;

				VFState s1(s);
				s1.AddPair(n1, candidates[i].second);
				assignment[n1] = candidates[i].second;
				bool stop = Search(s1, new_cost);
				assignment[n1] = NULL_NODE;
				if (stop)
					return true;
			}

			return false;
		}

	public:
		explicit ObjectiveMatchingEngine(const MatchingObjective& objective) : objective(objective),
			best_cost(0.0), calls(0), trials(0), found(false) {}

		/**
		* @brief Finds the cheapest matching reachable within the limits of the objective.
		* @param [in] s Initial VFState.
		* @return TRUE If a matching has been accepted.
		*/
		bool FindBestMatching(VFState& s)
		{
			uint32_t n = s.GetGraph1()->NodeCount();
			neighbors.assign(n, std::vector<nodeID_t>());
			assignment.assign(n, NULL_NODE);
			best.clear();
			best_cost = objective.has_initial_upper_bound ? objective.initial_upper_bound
				: (std::numeric_limits<double>::infinity)();
			calls = trials = 0;
			found = false;

			for (nodeID_t p = 0; p < n; p++)
			{
				std::vector<nodeID_t>& adjacent = neighbors[p];
				for (uint32_t i = 0; i < s.GetGraph1()->OutEdgeCount(p); i++)
					adjacent.push_back(s.GetGraph1()->GetOutEdge(p, i));
				for (uint32_t i = 0; i < s.GetGraph1()->InEdgeCount(p); i++)
					adjacent.push_back(s.GetGraph1()->GetInEdge(p, i));
				std::sort(adjacent.begin(), adjacent.end());
				adjacent.erase(std::unique(adjacent.begin(), adjacent.end()), adjacent.end());
			}

			Search(s, 0.0);
			return found;
		}

		/** Pairs (pattern node, target node) of the best matching; empty if none was found. */
		const MatchingSolution& GetBestMatching() const { return best; }
		double GetBestCost() const { return best_cost; }
		int64_t GetCallsCount() const { return calls; }
	};
}

#endif
