# The maximum affine rank of a 64-point flat Walsh spectrum

[中文](SUMMARY-zh.md) · English

Let $`S`$ consist of 64 distinct points in a binary vector space, each carrying a coefficient $`+1`$ or $`-1`$. If the signed Walsh sum equals $`+8`$ or $`-8`$ at every character, **the maximum affine rank of $`S`$ is exactly 14**. This is the case $`h=3`$ of Tarannikov’s conjecture. Tarannikov’s Theorem 2 supplies constructions in every dimension from 6 to 14. We prove the matching upper bound by excluding every higher dimension. [Original paper, p. 137](https://www.mathnet.ru/eng/dm65) · [Full proof](PROOF.md)

## Why the upper bound is 14

1. An example of rank greater than 14 could be projected successively along directions in which no pair collides, until it spans a 15-dimensional space. For each nonzero $`d`$, let $`t(d)`$ be the number of unordered pairs with difference $`d`$. Flatness makes every $`t(d)`$ even. Applying odd-support rank estimates to the rows obtained by folding along these directions shows that every $`t(d)`$ in this hypothetical example is at most 6. Counting four-point affine planes whose signs have negative product then produces a direction with exactly four pairs.
2. After quotienting along that direction, 56 positions retain odd coefficients, and each branch has two additional coefficients of absolute value 2. Quotient once more along the difference between the two double positions in one branch. The common odd support then has size 40, 44 or 48.
3. For these three sizes, the geometry of the quotient branches requires affine rank at least 11, 12 or 13, respectively. For every integer row of Walsh amplitude 8, the odd-support affine ranks at the same three sizes are at most 10, 11 and 12, respectively. Each case gives a contradiction.

| Size of the odd support after the second quotient | Minimum affine rank required by the quotient branches | Odd-support rank bound |
|---:|---:|---:|
| 40 | 11 | 10 |
| 44 | 12 | 11 |
| 48 | 13 | 12 |

The geometry of four outer double positions excludes the branch with 48 points and affine rank 12. The dimension hypothesis in the six-pair bound for the original hypothetical support matters. The extremal example in dimension 14 has a direction containing **32 pairs**, providing a counterexample if that hypothesis is dropped.

## Bounding the odd-support rank

At weights $`w=32,36,40,44,48`$, if the affine rank of the odd support exceeds $`w/4`$, choose $`w/4+2`$ affinely independent points and take their differences with the remaining points. Double counting forces a direction with just 2, 4 or 6 pairs. If it has $`j`$ pairs, the quotient row remains flat and its odd support loses exactly $`2j`$ points. The $`j`$ double fibers lost from the odd support yield a binary code of length $`j`$ in which every nonzero word has weight at least four. This bounds the increase in affine rank on lifting to the original space by $`j/2`$. Induction gives all five upper bounds from the impossibility of weight 20 and the rank bounds of 6 and 7 at weights 24 and 28. [Double counting, the code bound and the numerical estimates](ODD-RANK.md)

## Verification

- `Walsh64.sharp14 : HasWitness 14 ∧ UpperBound` constructs an example spanning the 14-dimensional cube and proves that every example spanning its ambient cube has dimension at most 14. For a support embedded in a higher-dimensional space, the manuscript first translates a support point to zero and then chooses coordinates on its affine span. Translation changes each Walsh sum only by a sign. Every character of the resulting linear subspace extends to the ambient space. The manuscript gives this reduction on paper. Attainability in ranks 6 through 13 follows from Tarannikov’s Theorem 2.
- `Walsh64.multiplicity_cap15` gives the six-pair bound for the 15-dimensional candidate. `Walsh64.full_of_weight48` shows that a 48-point terminal odd support must span 13 dimensions. [Lean entry point](lean/Walsh64/RoundEight.lean) · [How to run the checks](lean/README.md)
- `python -B check.py` independently checks all 16,384 Walsh values for the example attaining dimension 14. The program also checks the pinned index and explicit representatives used by the earlier classification argument. Lean proves the finite counts in the main proof directly.
- AI assisted in preparing the manuscript, and the existing reviews are by AI models. Human expert review of the manuscript is pending. We treat the case $`h=3`$ and make no claim of priority for the proof of the upper bound. [Review history of the earlier classification argument](REVIEW.md)
