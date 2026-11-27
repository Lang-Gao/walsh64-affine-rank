import Walsh64.OddRankDifferences
import Walsh64.CapTwentyFour

namespace Walsh64.OddRankDifferences

open PlaneRank PlaneCoordinates

theorem pair_direction {n} {xs : List (Cube n)} {a b : Cube n} (ha : a ∈ xs) (hb : b ∈ xs) (ne : a≠b) :
    vxor n a b ∈ directionsOf xs := by
  induction xs with
  | nil => contradiction
  | cons p ps ih =>
    change _ ∈ ps.map (vxor n p) ++ directionsOf ps
    rcases List.mem_cons.mp ha with e|hat
    · subst p; obtain h|h := List.mem_cons.mp hb
      · exact (ne h.symm).elim
      · exact List.mem_append_left _ (List.mem_map.mpr ⟨b,h,rfl⟩)
    · rcases List.mem_cons.mp hb with rfl|hb
      · rw [xorC n a b]; exact List.mem_append_left _ (List.mem_map.mpr ⟨a,hat,rfl⟩)
      · exact List.mem_append_right _ (ih hat hb)

private theorem omit_count {α : Type} [DecidableEq α] (xs : List α) (p : α) :
    (xs.filter (fun q => decide (q ≠ p))).length + xs.count p = xs.length := by
  induction xs with
  | nil => rfl
  | cons q xs ih =>
    by_cases e : q = p
    · subst q; simp [List.count_cons] at *; omega
    · simp [List.count_cons,e,beq_iff_eq] at *; omega

private theorem kept_count {α : Type} [DecidableEq α] (xs : List α) {p q : α} (ne : q≠p) :
    (xs.filter (fun t => decide (t ≠ p))).count q = xs.count q := by
  induction xs with
  | nil => rfl
  | cons t xs ih => by_cases e : t=p <;> by_cases f : t=q <;> simp_all [List.count_cons,beq_iff_eq]

theorem multiplicity_budget {α : Type} [DecidableEq α] (xs wanted : List α) (k : Nat)
    (nd : wanted.Nodup) (min : ∀ p ∈ wanted, k ≤ xs.count p) : k*wanted.length ≤ xs.length := by
  induction wanted generalizing xs with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨fresh,dd⟩ := List.nodup_cons.mp nd
    have bound := ih (xs.filter (fun t => decide (t≠p))) dd (fun t ht => by
      have diff : t≠p := fun eq => fresh (eq ▸ ht)
      rw [kept_count xs diff]
      exact min t (by simp [ht]))
    have top := min p (by simp)
    have mass := omit_count xs p
    simp only [List.length_cons,Nat.mul_add,Nat.mul_one]; omega

theorem odd_length {n} (g : Cube n → Int) : ((foldOddSupport g).length : Int) = CapHigh.oddWeight g := by
  let test := fun t => decide (g t % 2 = 1)
  have h := count_flags_list n test
  have eq (t) : (if test t then (1:Int) else 0) = g t%2 := by
    by_cases e : g t%2=1 <;> simp [test,e] <;> omega
  rw [funext eq,List.countP_eq_length_filter] at h
  exact h.symm

end Walsh64.OddRankDifferences