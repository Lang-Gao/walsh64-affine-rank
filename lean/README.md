# Formal verification in Lean

[中文](README-zh.md) · English

The main theorem from round eight is `Walsh64.sharp14 : HasWitness 14 ∧ UpperBound`. The project pins Lean 4.19.0 and uses the Lean standard library. `HasWitness n` requires the support of a signed, flat 64-point spectrum to affinely span the $`n`$-dimensional cube. The theorem constructs a witness for $`n=14`$ and proves $`n\le14`$ whenever `HasWitness n` holds. The project proves the geometric lemmas and counting results used by the theorem. The manuscript gives the change of coordinates from an arbitrary embedded support to its affine span. Tarannikov’s Theorem 2 gives constructions in ranks 6 through 13. [Mathematical proof and references](../PROOF.md)

| Theorem or module | What it verifies |
|---|---|
| `Walsh64.has_witness_14` | 64 distinct signed frequencies span dimension 14 and all Walsh values equal ±8. |
| `WeightTwentyEight.cubic_rank` | Every 28-point set with even moments through degree three has affine rank at most 7. |
| `OddRankCounting.small_direction_incidence` | The double-counting inequality for incidences between affinely independent points and the remaining points used to force a direction of small multiplicity. |
| `OddRankLift.fold_smaller` | For a nonzero direction with 2, 4 or 6 odd-point pairs, the size of the odd support after quotienting and the maximum rank loss. |
| `Walsh64.flat_odd_rank` | Upper bounds on the affine rank of the odd support of a flat integer row at five specified weights. |
| `Walsh64.multiplicity_cap15` | Every nonzero direction of a full-rank candidate in dimension 15 contains at most six pairs. |
| `Walsh64.full_of_weight48` | The 48 odd points after the second quotient must span dimension 13. |
| `Walsh64.sharp14` | The maximum affine rank is exactly 14. |

`hRank` is the linear rank after appending a constant coordinate of 1 to every frequency point. For a nonempty support it equals the affine rank plus one. The affine rank bound of 12 for 48 points thus corresponds to a homogeneous rank bound of 13 in Lean.

On Windows, run this command from the repository root.

~~~powershell
.\Check-Lean.ps1
~~~

In a standalone checkout, the script can use Lean 4.19.0 on `PATH`. On Linux or macOS, enter the repository’s `lean/` directory and run the following commands.

~~~sh
lake build
lake env lean -DwarningAsError=true Audit.lean
~~~

`Audit.lean` prints the type of the main theorem and the axioms it uses. The PowerShell checker accepts `propext`, `Classical.choice` and `Quot.sound`. The project also retains the earlier entry points that use an external classification for readers examining the proof history. The main theorem from round eight is independent of that classification. [Main theorem](Walsh64/RoundEight.lean) · [Full proof](../PROOF.md) · [Dependencies in round seven](../ROUND7.md)
