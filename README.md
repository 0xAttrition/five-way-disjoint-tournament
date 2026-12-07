# The 204-vertex five-way tournament

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24946993.svg)](https://doi.org/10.5281/zenodo.24946993)

0xAttrition, 2026

A 204-vertex tournament with disjoint Banks, Slater, Copeland, bipartisan and Markov sets.

![The 204-vertex tournament](tournament.png)

All 204 vertices and 20,706 arcs. Each arc has its winner's color and fades toward the loser. Gray vertices are in none of the five sets.

A tournament is a round robin with no draws. There are several standard ways to pick its winners:

- Copeland: the players with the most wins.
- Slater: the players who come first in a ranking that contradicts as few results as possible.
- Banks: the players at the top of a transitive subtournament that cannot be extended.
- Bipartisan: the players used by the optimal mixed strategy when two people each pick a player and the better one wins.
- Markov: the champion plays a random opponent and the winner stays on. The players who are champion most often in the long run.

Our [18-vertex tournament](https://github.com/0xAttrition/triple-disjoint-tournament) separates Copeland, Slater and Banks. Our [177-vertex tournament](https://github.com/0xAttrition/four-way-disjoint-tournament) adds the bipartisan set. This one adds Markov. To our knowledge it is the first explicit tournament where all five are pairwise disjoint.

We don't know whether 204 is minimal. Banks and Copeland alone need 13 vertices (Hudry 1999), so the minimum is between 13 and 204.

## The tournament

A 12-vertex tournament with each vertex replaced by a block. Row i, column j is 1 if block i beats block j.

```text
 i  row           size
 0  010100110001     1
 1  000101110011     1
 2  110101111110    36
 3  000011011011    36
 4  111000100101    36
 5  100010110001     1
 6  000100010110    31
 7  000010001011    27
 8  110011100011     1
 9  110101011011     1
10  100011000000     1
11  001000100010    32
```

Blocks 2, 3 and 4 are copies of the 36-vertex Brandt-Grundbacher tournament. The other blocks are regular, or nearly regular for size 32. `t204_data.json` has the full 204 by 204 matrix.

![The blocks](t204.png)

Each box is a block of vertices, with its size. Arcs not drawn go from left to right. Black blocks are in the Banks set, except for one vertex of block 11. Each gray block has 9 vertices in the bipartisan set and its other 27 in the Banks set.

- Copeland set: {1}, with 128 wins. Nobody else has more than 127.
- Slater set: {0}. The best ranking contradicts 4578 results between blocks, and any ranking with another block on top contradicts at least 4579.
- Markov set: {110}, the only vertex of block 5. It is champion 0.68677% of the time. The next best is at 0.68632%.
- Bipartisan set: 27 vertices, 9 in each of blocks 2, 3 and 4.
- Banks set: 114 vertices. Blocks 8 and 9, 31 vertices of block 11, and the other 27 vertices of each of blocks 2, 3 and 4.

Lean proves the Copeland, Slater, Markov and bipartisan sets in full. For Banks it proves what the theorem needs: the set is not empty, and it contains none of those 30 vertices. The full Banks set was computed in Python.

## Proof

Copeland is a direct count. For the bipartisan set, Lean checks an integer weight vector and proves that any optimal strategy has the same support. For Banks, a chain topped by 0, 1 or 110 projects to the 12-vertex tournament, where some vertex always beats the whole chain. A chain topped by a bipartisan vertex reduces to the 36-vertex tournament, which the kernel searches. For Slater, moving each block together never adds contradictions. That leaves a weighted ranking of 12 blocks, which a dynamic programming table settles. For Markov, Lean checks an integer vector against all 204 balance equations and proves that every stationary distribution is a multiple of it.

The definitions and the theorem are in `Challenge.lean`.

## Build

Needs Lean 4.36.0. Mathlib is not used.

```bash
lake build
```

The proof uses only Lean's three standard axioms.

The search and the Lean proof were done with AI (Gemini 4 Neon), and audited with a second model (Claude Opus 5.5).

## References

- G. Laffond, J.-F. Laslier. Slater's winners of a tournament may not be in the Banks set. Social Choice and Welfare 8 (1991), 355–363.
- G. Laffond, J.-F. Laslier, M. Le Breton. The bipartisan set of a tournament game. Games and Economic Behavior 5 (1993), 182–201.
- J.-F. Laslier. Tournament Solutions and Majority Voting. Springer, 1997.
- O. Hudry. A smallest tournament for which the Banks set and the Copeland set are disjoint. Social Choice and Welfare 16 (1999), 137–143.
- F. Brandt, F. Fischer. PageRank as a weak tournament solution. WINE 2007, 300–305.
- F. Brandt, F. Grundbacher. The Banks set and the bipartisan set may be disjoint. Social Choice and Welfare 66 (2026), 349–355.

## Citation

```bibtex
@misc{0xAttrition2026fiveway,
  author    = {0xAttrition},
  title     = {A 204-Vertex Tournament with Pairwise Disjoint Banks, Slater, Copeland, Bipartisan, and Markov Sets},
  month     = dec,
  year      = 2026,
  publisher = {Zenodo},
  version   = {1.0},
  doi       = {10.5281/zenodo.24946993},
  url       = {https://doi.org/10.5281/zenodo.24946993}
}
```
