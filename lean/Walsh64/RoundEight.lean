import Walsh64.OddRankInduction
import Walsh64.OddRankLift
import Walsh64.OddRankSmallDirection
import Walsh64.PairProjection

namespace Walsh64

/-- In any binary cube, the odd support of a flat integer Walsh row
of weight 32, 36, 40, 44, or 48 has affine dimension at most weight / 4. -/
theorem flat_odd_rank : OddRankEndpoint.FlatOddRank :=
  OddRankInduction.flat_odd_rank
    (fun g w sector wt large => OddRankDifferences.small_direction g w sector wt large)
    (fun g flat d hd j eq small => OddRankLift.fold_smaller g flat d hd j eq small)

/-- In a hypothetical full-span 15-dimensional witness, every nonzero
direction accounts for at most six unordered pairs of original frequencies. -/
theorem multiplicity_cap15 : MultiplicityCap15 :=
  OddRankEndpoint.cap_of_rank flat_odd_rank

/-- The six-pair cap in every full-rank candidate of dimension at least fifteen. -/
theorem multiplicity_cap {n} (large : 15 ≤ n) (f : Cube n → Int) (hf : CubeWitness n f) :
    PairCap n f := PairProjection.all_dimensions multiplicity_cap15 large f hf

/-- Tarannikov's conjecture for 64 frequencies. The same cube witness
predicate is used for attainability and for the universal upper bound. -/
theorem sharp14 : HasWitness 14 ∧ UpperBound :=
  OddRankEndpoint.sharp14_of_odd_rank flat_odd_rank

end Walsh64
