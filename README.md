# The maximum affine rank of a 64-point flat Walsh spectrum

**English** · [中文全文](README-zh.md) · [中文证明](PROOF-zh.md)

64 点带符号平坦 Walsh 谱的最大仿射秩恰为 **14**。

Let 64 distinct binary frequencies carry coefficients in {−1,1}. If their Walsh sum has magnitude 8 at every character, the largest possible affine dimension of the support is **14**. This is the case $`h=3`$ of Tarannikov’s conjecture for supports of size $`4^h`$. Theorem 2 of Tarannikov’s paper constructs examples in every affine dimension from 6 through 14. [Original conjecture, p. 137](https://www.mathnet.ru/eng/dm65) · [English edition](https://doi.org/10.1515/156939206778609769)

[Full proof](PROOF.md) · [Summary](SUMMARY.md) · [Odd-support rank bound](ODD-RANK.md) · [Lean verification](lean/README.md) · [Review history](REVIEW.md)

The upper bound follows from a rank estimate for the odd coefficients of a flat integer Walsh expansion. At odd-support sizes 32, 36, 40, 44 and 48 the affine dimensions are at most 8, 9, 10, 11 and 12. At sufficiently high rank, differences between an affine-independent subset and the remaining points force a direction with exactly two, four or six unordered pairs. Quotienting along it preserves flatness. A short binary-code bound controls the dimension recovered when lifting the odd support back. The two quotients of a hypothetical rank-15 witness give an incompatible lower bound at each possible final weight.

**Scope of the Lean proof.** In Lean 4.19.0, `Walsh64.sharp14 : HasWitness 14 ∧ UpperBound` constructs a signed 64-point example spanning the 14-dimensional cube and proves that any such example spanning its ambient cube has dimension at most 14. For a support embedded in a larger cube, the manuscript first translates one point to zero and chooses coordinates on its affine span. Translation multiplies each Walsh sum by a sign, and every character of the span extends to the ambient space. The manuscript gives this reduction on paper. For the intermediate ranks 6 through 13 it cites Tarannikov’s construction. [Main Lean theorem](lean/Walsh64/RoundEight.lean) · [Mathematical proof](PROOF.md)

The main theorem is independent of the classification data. The repository also includes an earlier classification argument with supplementary data from Wills, Jain and Singh. [Source and licence](catalogue/README.md)

## Reproduce the checks

Start in the repository root with Lean 4.19.0 available. On Windows, run the following in PowerShell.

~~~powershell
.\Check-Lean.ps1
python -B check.py
~~~

On Linux or macOS, run the following from the same directory.

~~~sh
(cd lean && lake build && lake env lean -DwarningAsError=true Audit.lean)
python3 -B check.py
~~~

The Lean audit prints the type and axioms of the main theorem. Its axiom report lists only `propext`, `Classical.choice` and `Quot.sound`. The PowerShell script also checks the reported axioms against that list. The optional Python check uses the standard library. It evaluates the rank-14 witness on all 16,384 characters and checks the supplementary representatives and the pinned catalogue index.

This AI-assisted manuscript includes reviews by AI models. Human expert review of the manuscript is pending. The result concerns the 64-point case ($`h=3`$), and we make no claim of priority.

The original code is available under the MIT License, and the manuscript and documentation under CC BY 4.0. The catalogue retains its upstream attribution. [License and attribution](LICENSE)
