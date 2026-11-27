import Walsh64.CapTwenty
import Walsh64.WeightTwentyFourFibers
import Walsh64.CosetOccupancy
import Walsh64.MomentLift

namespace Walsh64.WeightTwentyFour

open PlaneRank CapHigh CapMiddle

/-- The homogeneous rank of a 24-point minimum-residue support is at
most seven. For the ordinary affine dimension the bound is six. -/
theorem rank_of_twenty_four {n} (g : Cube n → Int) (div : Divisible 16 g) (wt : oddWeight g = 24) :
    hRank (foldOddSupport g) ≤ 7 := by
  obtain ⟨u,k,hk,small,big,_⟩ := eight_flat_cut g div wt
  exact WeightTwentyFourFibers.rank_of_coset_counts g div u k hk small big
    (CosetOccupancy.opposite_intersection g div u k hk small big)

/-- Pure geometry version for every ambient cube. Every 24-point binary
set orthogonal to polynomials of degree at most three has affine rank at most six. -/
theorem cubic_rank {n} (s : Cube n → Int) (binary : ∀ t, s t = 0 ∨ s t = 1)
    (mom : ∀ m ∈ Terminal.monomials n 3, total n (fun t => s t * monomial n m t)%2 = 0)
    (wt : total n s = 24) : hRank (foldOddSupport s) ≤ 7 := by
  obtain ⟨g,div,eq⟩ := MomentLift.lift_moments n 4 s (fun m hm => mom m (MomentLift.mask_covered n 3 m hm))
  have residue (t) : g t%2 = s t := by
    rw [eq]; rcases binary t with h|h <;> rw [h] <;> decide
  have rank := rank_of_twenty_four g div ((congrArg (total n) (funext residue)).trans wt)
  simpa only [foldOddSupport,eq] using rank

theorem catalogue_bound_24 : CubicRankBound 24 7 := fun s binary mom wt => cubic_rank s binary mom wt

/-- Subtract the origin spike to pass from a flat Walsh row to a
16-divisible integer row with the same odd positions. -/
theorem flat_rank_of_twenty_four {n} (g : Cube n → Int) (flat : Flat64 n g) (wt : oddWeight g = 24) :
    hRank (foldOddSupport g) ≤ 7 := by
  let v := fun t => g t - spike n 8 t
  have eq (t) : v t%2 = g t%2 := by
    by_cases e : t = origin n
    · subst t; simp only [v,spike_origin]; omega
    · simp only [v,spike_off _ _ _ e,Int.sub_zero]
  have div : Divisible 16 v := by
    intro x; change walsh n (fun t => g t - spike n 8 t) x % 16 = 0
    rw [walsh_sub,walsh_spike]; rcases signs_of_square _ (flat x) with w|w <;> rw [w] <;> decide
  have w := rank_of_twenty_four v div ((congrArg (total n) (funext eq)).trans wt)
  simpa only [foldOddSupport,eq] using w

/-- A full-dimensional 64-point Walsh-flat witness with a 20-pair
direction has dimension at most thirteen. -/
theorem dimension_of_twenty {n} (a : Cube (n+1) → Int) (ha : CubeWitness (n+1) a)
    (d : Cube (n+1)) (hd : d ≠ origin (n+1)) (twenty : pairSum (n+1) (fun v => atMag 1 (a v)) d = 20) :
    n+1 ≤ 13 := by
  obtain ⟨f,rows⟩ := CapTen.direction_rows a ha d hd 20 twenty
  have odd := odd_of_weight rows (by decide)
  have each (b : Bool) : outerRank (foldOddSupport (f false)) (foldDoubleSupport (f b)) ≤ 3 := by
    obtain ⟨t,ht⟩ := odd
    have atB : f b t%2 = 1 := (rows.common b t).trans ht
    have count := rows.doubles b
    have bound := CapTwenty.ten_doubles_rank (rows.flat b) (rows.values b) ⟨t,atB⟩ (by omega)
    rwa [common_odd_list rows b] at bound
  have inner := flat_rank_of_twenty_four _ (rows.flat false) rows.weight
  have joint := joint_rank_bound rows odd
  have first := each false
  have second := each true
  omega

theorem direction_ne_twenty (a : Cube 15 → Int) (ha : CubeWitness 15 a) (d : Cube 15) (hd : d ≠ origin 15) :
    pairSum 15 (fun v => atMag 1 (a v)) d ≠ 20 := by
  intro h
  have bound := dimension_of_twenty (n := 14) a ha d hd h
  omega

end Walsh64.WeightTwentyFour
