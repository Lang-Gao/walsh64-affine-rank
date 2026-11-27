import Walsh64.WeightTwentyEightRank

namespace Walsh64.OddRankCode

open PlaneRank CapHigh WeightTwentyEight

private def wt {n} (xs : List (Cube n)) (y : Cube n) : Int :=
  (xs.countP (fun t => decide (character n t y = -1)) : Nat)

private theorem one_position {n} (p : Cube n) :
    2 * total n (fun y => if character n p y = -1 then (1:Int) else 0) ≤ (2:Int)^n := by
  classical
  have norm := annihilator_rank [p]
  have small : rank [p] ≤ 1 := VisibleRank.rank_le_length [p]
  have bound : (2:Int)^rank [p] ≤ 2 := by
    exact_mod_cast (Nat.pow_le_pow_right (n:=2) (by decide) small)
  have nn : 0 ≤ total n (ann [p]) := by
    rw [←total_zero n]; apply total_mono; intro t; unfold ann; split <;> decide
  have lo := Int.mul_le_mul_of_nonneg_left bound nn
  have eq (y) : (if character n p y = -1 then (1:Int) else 0) + ann [p] y = 1 := by
    rcases character_sign n p y with h|h <;> simp [ann,h]
  have count := congrArg (total n) (funext eq)
  rw [total_add,total_one] at count
  omega

private theorem total_weight {n} (xs : List (Cube n)) :
    2 * total n (wt xs) ≤ xs.length * (2:Int)^n := by
  induction xs with
  | nil =>
    have eq : wt ([] : List (Cube n)) = fun _ => 0 := rfl
    rw [eq,total_zero]; simp
  | cons p xs ih =>
    have eq (y) : wt (p::xs) y = (if character n p y = -1 then (1:Int) else 0) + wt xs y := by
      simp [wt,List.countP_cons]; split <;> omega
    rw [funext eq,total_add]
    have one := one_position p
    simp only [List.length_cons,Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul]
    omega

/-- Linear binary evaluation codes with minimum nonzero weight at least four
have dimension at most 0, 1, 2 at lengths 2, 4, 6 respectively. Coordinates
can repeat, and a zero site represents a coordinate that is always zero. -/
theorem small_cut_rank {n} (xs : List (Cube n))
    (len : xs.length=2 ∨ xs.length=4 ∨ xs.length=6)
    (cut : ∀ y, let c := xs.countP (fun t=>decide (character n t y = -1)); c=0 ∨ 4≤c) :
    rank xs + 1 ≤ xs.length/2 := by
  classical
  have le (y) : 4 * (1:Int) ≤ wt xs y + 4*ann xs y := by
    by_cases zero : ∀p∈xs,character n p y=1
    · have nn : 0≤wt xs y := by unfold wt; omega
      have flag : ann xs y = 1 := if_pos zero
      rw [flag]; omega
    · have nz : xs.countP (fun t=>decide (character n t y = -1))≠0 := by
        intro eq; apply zero; intro p hp
        rcases character_sign n p y with h|h
        · exact h
        · have empty := List.countP_eq_zero.mp eq p hp
          simp [h] at empty
      have d := (cut y).resolve_left nz
      simp [ann,zero,wt]; omega
  have sum := total_mono n _ _ le
  rw [total_add,total_mul] at sum
  rw [total_one,total_mul] at sum
  have hi := total_weight xs
  have norm := annihilator_rank xs
  have nn : 0 ≤ total n (ann xs) := by
    rw [←total_zero n]; apply total_mono; intro t; unfold ann; split <;> decide
  have pos : 0 < (2:Int)^n := Int.pow_pos (by decide)
  apply Classical.byContradiction; intro bad
  have power (i : Nat) (h : i ≤ rank xs) : total n (ann xs) * (2:Int)^i ≤ 2^n := by
    rw [←norm]; apply Int.mul_le_mul_of_nonneg_left _ nn
    exact_mod_cast Nat.pow_le_pow_right (n:=2) (by decide) h
  rcases len with h|h|h
  · rw [h] at hi bad; have z := power 1 (by omega); omega
  · rw [h] at hi bad; have z := power 2 (by omega); omega
  · rw [h] at hi bad; have z := power 3 (by omega); omega

end Walsh64.OddRankCode
