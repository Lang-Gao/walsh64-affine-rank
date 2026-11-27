import Walsh64.NormalBounds
import Walsh64.Intermediate

namespace Walsh64

open Intermediate (Model dim points extend)
open Terminal (indicator)

/-- A classified representative, embedded into a larger ambient cube. -/
def RealizesIntermediate (m : Model) (k : Nat) (f : Cube (dim m+k) → Int) : Prop :=
  ∃ c : Coordinates (dim m+k), ∀ t, f (c.position t) % 2 = extend k (indicator (dim m) (points m)) t

/-- External coverage in the two smaller sectors, as it is used in the reduction. -/
def SmallSectorCoverage : Prop :=
  ∀ a i : Cube 13 → Int, BranchPair 13 a i →
    (countMag 13 1 a = 40 ∨ countMag 13 1 a = 44) →
    RealizesIntermediate .forty 2 a ∨ RealizesIntermediate .joined44 1 a ∨
      RealizesIntermediate .projected44 1 a

private theorem contradicts_flat {m k} {a : Cube (dim m+k) → Int}
    (h : RealizesIntermediate m k a) (flat : Flat64 _ a) : False := by
  obtain ⟨c,eq⟩ := h
  exact Intermediate.excludes_in_coordinates m k c a 64 eq flat

theorem weight48_of_small_coverage (small : SmallSectorCoverage) {a i} (r : BranchPair 13 a i) :
    countMag 13 1 a = 48 := by
  by_cases yes : countMag 13 1 a = 48
  · exact yes
  · have c := r.counts
    obtain h|h|h := small a i r (by omega)
    all_goals exact False.elim (contradicts_flat h r.activeFlat)

/-- Exactly four doubles and at least four outside imply pointwise that
every double is outside. This does not require choosing an affine basis. -/
theorem four_doubles_outside {n a i} (r : BranchPair n a i) (w : countMag n 1 a = 48)
    (u : OddNormal a) (hu : u.axis ≠ origin n) (v : Cube n) (hv : atMag 2 (i v) = 1) :
    character n v u.axis ≠ u.sign := by
  intro inside
  let outside := fun t => if character n t u.axis = u.sign then 0 else atMag 2 (i t)
  have minOutside : 4 ≤ total n outside := outside_four r _ hu _ u.constant
  have bound : total n (fun t => outside t + indicatorAt v t) ≤ countMag n 2 i := by
    apply total_mono
    intro t
    by_cases eq : t = v
    · subst t; simp [outside,inside,indicatorAt,hv]
    · simp only [indicatorAt,if_neg eq,Int.add_zero,outside]
      split <;> unfold atMag <;> split <;> decide
  rw [total_add,indicator_total] at bound
  have counts := r.counts
  omega

/-- The one remaining geometric obstruction after the small sectors are
classified. The normal is unique among nonzero axes constant on the odd support. -/
def FourOutsideImpossible : Prop :=
  ∀ a i : Cube 13 → Int, BranchPair 13 a i → countMag 13 1 a = 48 →
    ∀ u : OddNormal a, u.axis ≠ origin 13 →
      (∀ v : OddNormal a, v.axis ≠ origin 13 → v.axis = u.axis) →
      (∀ t, atMag 2 (i t) = 1 → character 13 t u.axis ≠ u.sign) → False

theorem rank_after_folding_of_small_and_four_outside (small : SmallSectorCoverage)
    (four : FourOutsideImpossible) : RankAfterFolding := by
  intro a i r
  have wt := weight48_of_small_coverage small r
  refine ⟨wt,?_⟩
  intro y k constant
  by_cases e : y = origin 13
  · exact e
  · obtain ⟨v,hv⟩ := odd_position r
    have sign := character_sign 13 v y
    rw [constant v hv] at sign
    let u : OddNormal a := ⟨y,k,sign,constant⟩
    have hu : u.axis ≠ origin 13 := e
    apply False.elim (four a i r wt u hu ?_ (four_doubles_outside r wt u hu))
    intro z hz
    by_cases h : z.axis = u.axis
    · exact h
    · have bound := two_normals_need_six r z u hz hu h
      have counts := r.counts
      omega

theorem upper_bound_of_cap_four_outside_catalogues (cap : MultiplicityCap15)
    (small : SmallSectorCoverage) (four : FourOutsideImpossible) (terminal : CatalogueCoverage) :
    UpperBound :=
  upper_bound_of_cap_rank_catalogue cap (rank_after_folding_of_small_and_four_outside small four) terminal

end Walsh64
