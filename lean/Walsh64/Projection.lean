import Walsh64.Coordinates
import Walsh64.Fibers
import Walsh64.Profiles

namespace Walsh64

/-- No nonzero linear character is constant on the support. -/
def FullAffine (n) (f : Cube n → Int) : Prop :=
  ∀ x c, (∀ t, f t ≠ 0 → character n t x = c) → x = origin n

private def triangular : Nat → Nat
  | 0 => 0
  | n+1 => n + triangular n

private theorem difference_length (xs : List Nat) :
    (Terminal.differences xs).length = triangular xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [Terminal.differences, List.length_append,
      List.length_map, List.length_cons, triangular, ih]

theorem length_bound {α : Type} [DecidableEq α] (xs ys : List α) (hn : xs.Nodup)
    (hs : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    have ha := hs a (by simp)
    obtain ⟨hna, hnx⟩ := List.nodup_cons.mp hn
    have hl := ih (ys.erase a) hnx (fun x hx => by
      have hne : x ≠ a := fun he => hna (he ▸ hx)
      simpa [hne, Ne.symm hne] using hs x (by simp [hx]))
    have he := List.length_erase_of_mem ha
    have hy : 0 < ys.length := List.length_pos_of_mem ha
    simp only [List.length_cons]; omega

/-- A 64-point set realizes at most 2016 distinct nonzero differences. -/
theorem missing_direction (xs : List Nat) (size : xs.length = 64)
    (N : Nat) (large : 2017 < N) :
    ∃ d, d < N ∧ d ≠ 0 ∧ d ∉ Terminal.differences xs := by
  apply Classical.byContradiction
  intro no
  have sub (x) (hx : x ∈ List.range N) : x ∈ 0 :: Terminal.differences xs := by
    by_cases hz : x = 0
    · simp [hz]
    · by_cases hm : x ∈ Terminal.differences xs
      · simp [hm]
      · exact (no ⟨x,List.mem_range.mp hx,hz,hm⟩).elim
  have h := length_bound _ _ (List.nodup_range) sub
  rw [List.length_range, List.length_cons, difference_length, size] at h
  have hnum : triangular 64 = 2016 := rfl
  omega

/-- In coordinates whose leading axis is missing from the difference
set, zero and nonzero endpoints never collide. Folding preserves full
affine span, flatness, and all 64 singleton coefficients. -/
theorem collision_free_projection (n) (f : Cube (n+1) → Int)
    (span : FullAffine (n+1) f) (signed : ∀ t, signedOrZero (f t))
    (flat : ∀ x, walsh (n+1) f x * walsh (n+1) f x = 64)
    (miss : ∀ t, f (false,t) = 0 ∨ f (true,t) = 0) :
    FullAffine n (fold n f false) ∧ (∀ t, signedOrZero (fold n f false t)) ∧
    countMag n 1 (fold n f false) = 64 ∧
    (∀ x, walsh n (fold n f false) x * walsh n (fold n f false) x = 64) := by
  have hsg (t) : signedOrZero (fold n f false t) := by
    rcases miss t with h|h
    · simpa [fold, h] using signed (true,t)
    · simpa [fold, h] using signed (false,t)
  have hsp : FullAffine n (fold n f false) := by
    intro x c h
    have hp : (false,x) = origin (n+1) := by
      apply span (false,x) c
      intro ⟨b,t⟩ ht
      have hj : fold n f false t ≠ 0 := by
        cases b <;> rcases miss t with hf|hf <;> simp_all [fold]
      cases b <;> simpa [character] using h t hj
    exact congrArg Prod.snd hp
  have hsq := flat_fold n f 64 flat false
  have he := flat_energy n _ 64 hsq
  rw [energy_sum] at he
  have hc : countMag n 1 (fold n f false) =
      total n (fun t => fold n f false t * fold n f false t) := by
    apply congrArg (total n); funext t
    rcases hsg t with h|h|h <;> simp [h, atMag]
  exact ⟨hsp,hsg,hc.trans he,hsq⟩

end Walsh64
