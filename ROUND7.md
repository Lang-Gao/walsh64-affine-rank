# Round seven — Direction multiplicities and the 48-point rank-12 branch

English · [简体中文](ROUND7-zh.md)

> This note records the classification argument used in round seven. In round eight the odd-support rank bound gave a proof of the main theorem, `Walsh64.sharp14`, independent of classification. The external inputs listed below apply to the round seven theorems. [Current proof and scope of verification](README.md)

**27 November 2026.** Let $`S\subseteq\mathbb F_2^n`$ consist of 64 distinct frequencies with coefficients in $`\{-1,1\}`$ and all Walsh sums equal to $`\pm8`$. For a nonzero direction $`d`$, write $`t(d)`$ for the number of unordered pairs satisfying $`x+y=d`$. We distinguish the original 64-point support from the support of the odd coefficients after a quotient.

## The two targets and the combined theorem

| Lean theorem | Mathematical conclusion | External input |
|---|---|---|
| `full_of_weight48` | If the actual pair of branches after the second quotient has 48 common odd points, those points affinely span the 13-dimensional quotient. This excludes affine rank 12. | None |
| `multiplicity_cap_of_catalogues` | For a hypothetical candidate affinely spanning dimension 15, each nonzero direction satisfies $`t(d)\le6`$. Since the pair count is even, its possible values are 0, 2, 4 and 6. | Classification of triorthogonal point sets as specified in the table below |
| `sharp14_of_catalogues` | A witness attains affine rank 14, and every signed 64-point flat spectrum has affine rank at most 14. | The entries used in the direction table, coverage at 40 and 44 points after the second quotient, and coverage by the six terminal classes at 48 points and rank 13 |

The full-rank hypothesis in dimension 15 is essential for the six-pair cap. The explicit rank-14 witness has a direction containing exactly 32 pairs. The Lean theorem is `Endpoint.has_period_witness_14`. Likewise, the first theorem uses the coefficients and spanning properties of the actual flat branches. A 48-point set of rank 12 with an even number of pairs in every direction can exist. [Combined Lean theorem](lean/Walsh64/RoundSeven.lean) · [Witness](lean/Walsh64/EndpointCube.lean)

## Excluding the original direction multiplicities

After quotienting along an original direction, the two flat rows have the same odd support $`D`$. It has $`|D|=64-2t`$ points, and each row also has $`t/2`$ coefficients of magnitude 2. Each use of “classification” below refers to a dimension bound or coverage by representatives for binary point sets. These inputs appear as parameters in the Lean theorems. All dimensions in the table are affine dimensions.

| Unordered pairs in the original direction | Odd points after the quotient | Reason for exclusion |
|---:|---:|---|
| Odd | — | Flatness makes the signed correlation sum zero in every nonzero direction, so the pair count is even. |
| 26, 28, 30 | 12, 8, 4 | A nonempty odd support has at least 16 points. |
| 32 | 0 | Dividing both rows by 2 gives two 16-point flat spectra. Combining them bounds the original rank by 14. |
| 24 | 16 | Equality in the minimum-weight bound forces the odd support to be an affine 4-flat. The outside projection in each row has rank at most 4. The original rank is at most 13, independently of classification. |
| 22 | 20 | The cubic moment conditions and Parseval’s identity exclude weight 20. |
| 20 | 24 | Lean proves unconditionally that every 24-point set with even moments through degree three has affine rank at most 6. The outside projections in the two rows each have rank at most 3, so the original rank is at most 13. |
| 18 | 28 | Each outside projection has rank at most 3. The 28-point classification bounds the affine rank by 7. |
| 16 | 32 | Each outside projection has rank at most 3. If a row attains 3, the inner support has affine rank at most 7. In the remaining cases the 32-point classification bounds the affine rank by 9. |
| 14 | 36 | Each outside projection has rank at most 2. The corrected 36-point classification bounds the affine rank by 9. |
| 12 | 40 | The slice constraints for at most six doubled points per row give affine rank at least 12 for the common odd support. The classification bound at 40 points is 11. |
| 10 | 44 | The odd support has affine rank at least 12. The classification bound at 44 points is 12, and each of the two representatives attaining it has a direction with just one pair. |
| 8 | 48 | First one proves unconditionally that the odd support affinely spans dimension 14. The unique representative in this sector has exactly one pair in the direction with integer bitmask 4096. |

For a fixed nonzero direction, the 64 points form at most 32 disjoint pairs. The table covers all counts greater than 6. The eight-pair case uses the classification at **48 points and rank 14**. The terminal step in the subsequent upper-bound argument uses the classification at **48 points and rank 13**. [Proof and classification entries](PROOF.md)

## The rank contradiction in the 48-point branch

Suppose the 48 odd points affinely span a 12-dimensional hyperplane in the 13-dimensional quotient. The other row’s four doubled coefficients all lie outside. Flatness forces their positions to form an affine plane and their four signs to have positive product. Fold along the two directions of the plane. After division by 2, each of the three slices indexed by a nontrivial character gives an integer spectrum of amplitude 4. The union of their supports contains the image of the original odd support.

Let $`d`$ count the doubled coefficients in one row and let $`H`$ be the linear rank of its support after lifting each point $`p`$ to $`(1,p)`$. A product in the Gaussian integers gives $`H+d\le7`$. The symmetric difference of the three odd supports is empty. Together with the intersection sizes, this bounds the homogeneous rank of the union of the three rows by 10, hence its affine rank by 9. Restoring the two folded directions gives affine rank at most $`9+2=11`$ for the original odd points, contradicting the assumed rank 12. This argument covers the entire branch and dispenses with a separate enumeration of the 85 classes at this rank. [Single-row inequality](lean/Walsh64/GaussianRow.lean) · [Union of three rows](lean/Walsh64/PlaneRank.lean) · [Branch exclusion](lean/Walsh64/ExcludeRankTwelve.lean)

## Removing the classification input at 24 points

A 24-point set with even moments through degree three always admits a cut into 8 and 16 points. The eight-point side is an affine 3-flat. On the other side, every occupied coset of its direction space contains exactly four points. If the original affine rank were at least 7, the five positions in the quotient would be affinely independent. An affine function could then select a single four-point fibre, giving a four-point set with even moments through degree two. Every nonempty set satisfying those moment conditions has at least eight points. The Lean theorem `WeightTwentyFour.cubic_rank` applies to binary point sets in any dimension. [Integer lift of the general moment conditions](lean/Walsh64/MomentLift.lean) · [24-point theorem and the 20-pair direction](lean/Walsh64/WeightTwentyFourEndpoint.lean)

## Independent verification

Run `.\Check-Lean.ps1` from the repository root. The script uses Lean 4.19.0, builds the main entry point and checks the axiom reports from `Audit.lean`. Run `python -B check.py --index catalogue/index.json` to check the pinned index, the one-pair certificates for the finite representatives and the witness attaining dimension 14. Classification completeness and coverage in affine coordinates are explicit parameters of the round seven theorem `sharp14_of_catalogues`. The release notes give the pinned index identifier, download location and classification paper. [Release notes](README.md)
