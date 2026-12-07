# Five-Way Disjoint Tournament (Order 204)

0xAttrition, 2026

A 204-vertex strict tournament whose Banks, Slater, Copeland, Bipartisan, and Markov sets are all nonempty and mutually pairwise disjoint (with the Markov set contained in the Uncovered set), formalized in pure Lean 4 without Mathlib.

## Construction

The tournament is a weighted modular composition `T204 = Q12[M_0, ..., M_11]` on a 12-vertex quotient `Q12` with block sizes `[1, 1, 36, 36, 36, 1, 31, 27, 1, 1, 1, 32]` (total 204 vertices):

- Blocks 2, 3, and 4 are three copies of the 36-vertex Brandt-Grundbacher tournament (`BG36`), forming a 3-cycle in `Q12` that beats every other block with positive margin in the Nash equilibrium. The Bipartisan set is the union of the three 9-vertex bipartisan supports of `BG36` (27 vertices total).
- The remaining blocks are near-regular tournaments (or singletons) sized to separate the unique Slater winner (vertex `0`), the unique Copeland winner (vertex `1`), and the unique Markov winner (vertex `110`, block `5`) from each other and from both `BA(T204)` and `BP(T204)`.

Summary of the five solution sets on `T204`:

- Copeland set: `{1}`, with 128 wins (every other vertex has at most 127 wins).
- Slater set: `{0}`, with weighted quotient cost 4578 (every other top vertex costs at least 4579 on the quotient, and internal block costs cancel out).
- Markov set: `{110}`, with strictly maximum stationary probability in the unique stationary distribution of the strongly connected tournament Markov chain (`MA(T204) ⊆ UC(T204)`).
- Bipartisan set: 27 vertices (the 9-vertex bipartisan support inside each of blocks 2, 3, and 4), certified by an exact integer Nash equilibrium vector.
- Banks set: nonempty (for example, vertex `11` is in the Banks set) and disjoint from `{0}`, `{1}`, `{110}`, and all 27 Bipartisan vertices.

The exact quotient matrix and block weights are stored in `t204_data.json`.

## Proof

The self-contained definitions and main theorem (`FiveWayDisjoint.exists_five_way_disjoint_tournament_order_204`) are in `Challenge.lean`.

- `FiveWayDisjoint/Bipartisan.lean`: Skew-symmetric complementary slackness and exact integer Nash certificate for the 27-vertex Bipartisan set.
- `FiveWayDisjoint/CopelandBanks.lean`: Exact block out-degree counting for `CO(T204) = {1}`, modular projection to `Q12` for `0, 1, 110 ∉ BA(T204)`, modular projection to `BG36` plus kernel-checked pruned DFS for `BP(T204) ∩ BA(T204) = ∅`, and finite maximality for `BA(T204) ≠ ∅`.
- `FiveWayDisjoint/SlaterDP.lean`: Kernel-checked 4,096-entry Held-Karp dynamic programming table on `Q12` proving minimum weighted upsets 4578 overall and at least 4579 for any ordering not starting at 0.
- `FiveWayDisjoint/Slater.lean`: Modular Slater collapse and internal optimum cancellation proving `SL(T204) = {0}`.
- `FiveWayDisjoint/Markov.lean`: Exact integer stationary balance certificate on all 204 vertices, 3-step strong connectivity via `Q12`, the Maximum Ratio Principle proving `MA(T204) = {110}`, and a general proof of `MA(T) ⊆ UC(T)`.

## Build

Requires Lean 4.36.0. Mathlib is not used.

```bash
lake build
```

The proof uses only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and no `native_decide`.
