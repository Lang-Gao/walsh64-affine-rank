import Walsh64.ReviewedReduction
import Walsh64.ExcludeRankTwelve
import Walsh64.CapPeriod
import Walsh64.CapHigh
import Walsh64.CapTwentyFour
import Walsh64.CapMiddle
import Walsh64.CapTen
import Walsh64.CapEight
import Walsh64.CapTwelveDirection
import Walsh64.WeightTwentyFourEndpoint
import Walsh64.CapSixteenGraph

namespace Walsh64

/-- At weight 48 the actual second quotient has full affine span in
dimension 13. Neither the direction cap nor a catalogue is an input. -/
theorem full_of_weight48 {a i : Cube 13 → Int} (r : BranchPair 13 a i)
    (wt : countMag 13 1 a = 48) : FullAffine 13 (fun t => a t % 2) := by
  intro y k constant
  by_cases e : y = origin 13
  · exact e
  · obtain ⟨p,hp⟩ := odd_position r
    have sign := character_sign 13 p y
    rw [constant p hp] at sign
    let u : OddNormal a := ⟨y,k,sign,constant⟩
    have hu : u.axis ≠ origin 13 := e
    apply False.elim (four_outside_impossible a i r wt u hu ?_ (four_doubles_outside r wt u hu))
    intro v hv
    by_cases eq : v.axis = u.axis
    · exact eq
    · have minDoubles := two_normals_need_six r v u hv hu eq
      have counts := r.counts
      omega

theorem rank_after_folding_of_set_catalogue (small : SmallSetCatalogue) : RankAfterFolding := by
  intro a i r
  have weight := weight48_of_small_coverage (small_coverage_of_set_catalogue small) r
  exact ⟨weight,full_of_weight48 r weight⟩

/-- The rank-12 geometric premise of the round-six theorem is discharged. -/
theorem sharp14_of_cap_and_catalogues (cap : MultiplicityCap15) (small : SmallSetCatalogue)
    (terminal : CatalogueCoverage) : HasWitness 14 ∧ UpperBound :=
  ⟨has_witness_14, upper_bound_of_cap_rank_catalogue cap (rank_after_folding_of_set_catalogue small) terminal⟩

/-- Exact list of multiplicities above six still left by the unconditional
arithmetic and period reductions. Membership is a necessary condition. -/
def remainingLarge (t : Int) : Prop :=
  t = 8 ∨ t = 10 ∨ t = 12 ∨ t = 14 ∨ t = 16 ∨ t = 18

theorem direction_cases15 (f : Cube 15 → Int) (hw : CubeWitness 15 f)
    (d : Cube 15) (hd : d ≠ origin 15) :
    let t := pairSum 15 (fun p => atMag 1 (f p)) d
    t ≤ 6 ∨ remainingLarge t := by
  have bounds := CapHigh.direction_restriction 14 f hw d hd
  have noPeriod := Period.no_period_15 f hw d hd
  have no20 := WeightTwentyFour.direction_ne_twenty f hw d hd
  have no24 := CapTwentyFour.no_twenty_four_15 f hw d hd
  dsimp only at bounds ⊢
  let t := pairSum 15 (fun p => atMag 1 (f p)) d
  change 0 ≤ t ∧ t % 2 = 0 ∧ (t ≤ 24 ∨ t = 32) ∧ t ≠ 22 at bounds
  change t ≠ 32 at noPeriod
  change t ≠ 24 at no24
  change t ≠ 20 at no20
  change t ≤ 6 ∨ remainingLarge t
  unfold remainingLarge
  apply Classical.byContradiction; intro h
  omega

theorem cap_iff_remaining_excluded : MultiplicityCap15 ↔
    ∀ f, CubeWitness 15 f → ∀ d, d ≠ origin 15 →
      ¬ remainingLarge (pairSum 15 (fun p => atMag 1 (f p)) d) := by
  constructor
  · intro h f hf d hd
    have small := h f hf d hd
    unfold remainingLarge
    omega
  · intro h f hf d hd
    exact (direction_cases15 f hf d hd).resolve_right (h f hf d hd)

/-- The first-fold classification inputs are solely about binary sets,
their cubic parity moments, affine ranks, and affine representatives.
For CubicRankBound the numerical rank is the homogeneous rank. -/
structure DirectionCatalogues : Prop where
  weight48 : CapEightCatalogue.Catalogue48
  weight44 : CapTen.Catalogue44
  weight40 : CapTwelve.Catalogue40
  weight36 : CapMiddle.CubicRankBound 36 10
  weight32 : CapMiddle.CubicRankBound 32 10
  weight28 : CapMiddle.CubicRankBound 28 8

/-- Every nonzero direction has at most six unordered pairs, given
the stated classification of cubic-orthogonal sets. -/
theorem multiplicity_cap_of_catalogues (cat : DirectionCatalogues) : MultiplicityCap15 := by
  apply cap_iff_remaining_excluded.mpr
  intro a ha d hd
  have e := CapEight.direction_ne_eight cat.weight48 a ha d hd
  have j := CapTen.direction_ne_ten cat.weight44 a ha d hd
  have k := CapTwelve.direction_ne_twelve cat.weight40 a ha d hd
  have l := CapMiddle.direction_ne_fourteen cat.weight36 a ha d hd
  have m := CapSixteen.direction_ne_sixteen cat.weight32 a ha d hd
  have n := CapMiddle.direction_ne_eighteen cat.weight28 a ha d hd
  unfold remainingLarge
  omega

/-- Classification-only sharp bound for the original signed 64-point problem. -/
theorem sharp14_of_catalogues (directions : DirectionCatalogues) (small : SmallSetCatalogue)
    (terminal : CatalogueCoverage) : HasWitness 14 ∧ UpperBound :=
  sharp14_of_cap_and_catalogues (multiplicity_cap_of_catalogues directions) small terminal

end Walsh64
