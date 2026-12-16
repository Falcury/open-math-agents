# Graham’s inequality fails for the Cartesian square of one graph

[Standalone Lean proof](PebblingSquare.lean) · [Problem](https://www.openproblemgarden.org/op/pebbling_a_cartesian_product) · [Assigned step](https://lefttosolve.com/p/opg-pebbling-a-cartesian-product.R1.H2.R3.H2)

For a graph H let π(H) be the smallest number of pebbles such that, from every placement, a pebble can reach any prescribed vertex. A move consumes two pebbles at a vertex and adds one at a neighbor.

**There is a finite connected noncomplete graph H with**

$$\pi(H)=2^{200},\qquad \pi(H\square H)\ge 2^{400}+16.$$

In particular, restricting the two factors to noncomplete graphs of order at least four, or even requiring them to be identical, does not rescue the inequality. The proof gives a lower bound for the square, with no claim of optimality.

## The graph

The vertices are arranged in levels 0 through 200. Level 0 has one vertex x and level 200 has one vertex s. Give x the empty set of labels and s the full set of labels. Labels are integers from 0 to 31.

| Labels | Group size | Cost per label |
|---|---:|---:|
| 0 | 1 | 0 |
| 1 | 1 | 16 |
| 2–3 | 2 | 8 |
| 4–7 | 4 | 4 |
| 8–15 | 8 | 2 |
| 16–31 | 16 | 1 |

A **gate** is any set containing 0 whose total cost is at most 16. At each level 1 through 99 there is one vertex for each singleton label set. At each level 100 through 199 there is one vertex for each gate. Make each level a clique. Between consecutive levels join vertices exactly when the lower set is contained in the upper set. There are no other edges.

Every vertex lies on an increasing path from x to s. For each label, the gate containing just that label and 0 works. Every gate can be entered along label 0. No edge skips a level. The graph therefore has diameter 200. An independent count gives 21,874,170 gates and 2,187,420,170 vertices. The Lean proof uses only the elementary upper bound of 201 times 2³² vertices. The exact count follows by summing the coefficients of degrees 0 to 16 in

$$(1+t^{16})(1+t^8)^2(1+t^4)^4(1+t^2)^8(1+t)^{16}.$$

## Why a gate captures at least half of any set

First remove 0, which comes free. Given m distinct remaining labels, put k = ⌈m/2⌉. For k positive, at least k of the labels are at least k, since at most k−1 lie below k. Choose any k of these. If b is the largest power of two at most k, at most 2b−k chosen labels have cost 16/b. All others cost at most 8/b. So the total cost is at most

$$(2b-k)\frac{16}{b}+(2k-2b)\frac{8}{b}=16.$$

If m is zero, take just the free label. Lean checks the equivalent 32-entry table in `budgetTable` and proves the selection in `half`.

## Why one copy needs exactly 2²⁰⁰

Fewer pebbles at x cannot reach s. Weight a pebble at level j by 2ʲ. Every move preserves or decreases total weight.

For sufficiency we use the layered graph lemma from [Qiyuan Gu’s formalization](https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/f12e980c1fd85628549db6f8c2ff60e0f7a36424/graham-pebbling/lean/GrahamPebbling/Sec3). The proof is included in the Lean file. The graph has complete intermediate levels, increasing paths through every vertex, and a common vertex at level 99 on paths to all later vertices. Also 3|V|² < 2⁹⁹. Under these hypotheses, a failed placement of 2²⁰⁰ pebbles could only fail at s. It would have M < 2⁹⁹ pebbles away from x, all in levels 1 through 98. The estimate comes from routing pairs onto a path through the target, then bounding the losses from rounding at the off-path vertices. See `Peb3.Hyp.solves_all`.

Write Q = 2¹⁰⁰. Each pebble delivered to a specified gate at level 100 normally costs Q pebbles at x. We must save M pebbles at x.

* Pair off as many of the M pebbles as possible within each label. For a pair at levels j ≤ k, spend 2ᵏ−2ʲ pebbles from x to bring the lower pebble to the higher one along that label. Use the pair there to move to label 0 at the same level, or keep one pebble there if the label already is 0. Now spend Q−2ᵏ to reach any specified gate. This saves at least two pebbles for every pair, independently of the gate.
* The remaining pebbles have distinct labels. Choose a gate containing at least half their labels. Each captured pebble at level j saves 2ʲ ≥ 2 along its path to that gate. Ignore the rest.

These savings cover all M missing source pebbles. The number of groups used is at most M < Q, so there is room to make all these deliveries. Use any remaining budget for ordinary deliveries until Q pebbles are at the gate. From there, 100 more upward steps along its repeated gate label reach s. These arguments are `use_two`, `pack`, `to_gate` and `all_reach`.

## Why the square needs more

Pair each of the five positive label groups with the group in reverse order. Thus the group of size 1 pairs with that of size 16, the group of size 2 with that of size 8, and the group of size 4 with itself. Use **all ordered pairs** in each resulting rectangle. There are five rectangles of 16 pairs each. In either coordinate, the number of occurrences of each label is exactly its cost.

Put one pebble on each of the 80 corresponding pairs of level-1 vertices and put B = 2⁴⁰⁰−65 pebbles at (x,x). There are 2⁴⁰⁰+15 pebbles in all. The target is (s,s).

For a product vertex v at levels j,k, give each pebble weight w(v) = 2ʲ⁺ᵏ. Let A(v) consist of those of the 80 pairs whose first and second labels belong to the respective label sets at v. For every set U of product vertices, every reachable distribution C satisfies

$$\sum_{v\in U} C(v)w(v)\;\le\; B+4\left|\bigcup_{v\in U} A(v)\right|.$$

Initially this counts the source pile and the indicated singletons, each of weight 4. To check a move from u to v, observe that

$$w(v)+4|A(u)\setminus A(v)|\le 2w(u).$$

For an upward move, the weight doubles and the accessible set can only grow. For any other move the new weight is at most the old one, and 4|A(u)| ≤ w(u). Indeed, below level 100 in both coordinates, at most one pair is accessible and a nonempty pair requires both levels positive. Once either level reaches 100, even all 80 pairs cost just 320.

If the move enters U from outside, apply the old bound to U ∪ {u}. Subtracting the weight of the consumed pair pays for both the new pebble and any extra labels counted at u. The other cases follow by weight monotonicity. This proves the invariant for all moves, including backward and sideways moves. See `safe_step` and `charge`.

For the last move into (s,s), the predecessor must have levels 199 and 200 in some order. Its gate restricts one coordinate and hence allows at most 16 pairs. Two pebbles there would have weight 2⁴⁰⁰, but the singleton cut permits at most

$$B+4\cdot16=2^{400}-1.$$

So the target stays empty. This is `blocked`. The final lemmas establish that the minimum in the definition exists, transport the construction to numbered vertices, and negate the exact H2 from [PR #292669](https://github.com/lefttosolve2/open-math-agents/pull/292669).

## Verification and provenance

Lean 4.33.1 checked the result both against the merged reduction and in a file importing only Mathlib. Run `lake env lean PebblingSquare.lean` in the matching Mathlib checkout. The final axiom reports for `exact_factor`, `square_lower` and `refutation` contain only propext, Classical.choice and Quot.sound. Lean emits warnings about its default threshold for simplifying large exponents. The kernel checks the corresponding arithmetic.

The starting point was [Qiyuan Gu’s single-edge counterexample](https://zenodo.org/records/25234282), December 2026. Its first factor is complete and has two vertices, so it does not by itself refute this step. This proof adapts the layered graph and the generic factor argument. The dyadic gate family, the five rectangles and the cut proof give the equal-factor construction here. I have not established priority for the equal-factor result.

The file credits Gu’s Apache-2.0 code, the project’s definitions by @Dugongue and the isomorphism argument in @zxcipo753’s reduction. The [license](Square/Gu/LICENSE) accompanies the source.

