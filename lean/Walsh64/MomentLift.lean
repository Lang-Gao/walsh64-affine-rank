import Walsh64.CapHigh

namespace Walsh64.MomentLift

open CapHigh

/-- Monomial masks of degree strictly less than h, in least-bit order. -/
def masks : Nat → Nat → List Nat
  | _,0 => []
  | 0,_+1 => [0]
  | n+1,h+1 => (masks n (h+1)).map (fun m => 2*m) ++
      (masks n h).map (fun m => 2*m+1)

/-- Lift a binary orthogonality condition to an integer-valued array
whose Walsh transform has the full prescribed divisibility. Opposite
coordinate slices are reconstructed from a lifted sum and one lifted half. -/
theorem lift_moments (n h : Nat) (f : Cube n → Int)
    (test : ∀ m ∈ masks n h, total n (fun t => f t * monomial n m t)%2 = 0) :
    ∃ g : Cube n → Int, Divisible ((2:Int)^h) g ∧ ∀ t, g t%2 = f t%2 := by
  induction n generalizing h with
  | zero =>
    cases h with
    | zero => exact ⟨f, by intro x; simp, fun _ => rfl⟩
    | succ h =>
      have z := test 0 (by simp [masks])
      simp only [total,monomial,Int.mul_one] at z
      exact ⟨fun _ => 0, fun _ => Int.zero_emod _, fun t => by cases t; simpa using z.symm⟩
  | succ n ih =>
    cases h with
    | zero => exact ⟨f, by intro x; simp, fun _ => rfl⟩
    | succ h =>
      let pair := fun t => f (false,t) + f (true,t)
      let top := fun t => f (true,t)
      have ht (m) (hm : m ∈ masks n h) : total n (fun t => top t * monomial n m t)%2 = 0 := by
        have test' := test (2*m+1) (List.mem_append_right _ (List.mem_map.mpr ⟨m,hm,rfl⟩))
        have b : (2*m+1).testBit 0 = true := Nat.mod_two_eq_one_iff_testBit_zero.mp (by omega)
        have d : (2*m+1)/2 = m := by omega
        simpa [total,monomial,b,d,total_zero,top] using test'
      have hp (m) (hm : m ∈ masks n (h+1)) : total n (fun t => pair t * monomial n m t)%2 = 0 := by
        have test' := test (2*m) (List.mem_append_left _ (List.mem_map.mpr ⟨m,hm,rfl⟩))
        have b : (2*m).testBit 0 = false := Nat.mod_two_eq_zero_iff_testBit_zero.mp (by omega)
        have d : (2*m)/2 = m := by omega
        simpa [total,monomial,b,d,pair,Int.add_mul,total_add] using test'
      obtain ⟨A,divA,eqA⟩ := ih (h+1) pair hp
      obtain ⟨B,divB,eqB⟩ := ih h top ht
      let out : Cube (n+1) → Int := fun (b,t) => if b then B t else A t - B t
      refine ⟨out,?_,?_⟩
      · intro ⟨b,x⟩
        obtain ⟨j,hj⟩ := Int.dvd_of_emod_eq_zero (divA x)
        obtain ⟨k,hk⟩ := Int.dvd_of_emod_eq_zero (divB x)
        cases b
        · simp only [walsh,out,Bool.false_eq_true,↓reduceIte,walsh_sub,Int.sub_add_cancel]
          exact divA x
        · simp only [walsh,out,Bool.false_eq_true,↓reduceIte,walsh_sub]
          apply Int.emod_eq_zero_of_dvd
          refine ⟨j-k,?_⟩
          change walsh n A x - walsh n B x - walsh n B x = (2:Int)^(h+1)*(j-k)
          rw [hj,hk,Int.mul_sub,Int.pow_succ,Int.mul_right_comm ((2:Int)^h) 2 k]
          omega
      · intro ⟨b,t⟩
        have p := eqA t; have q := eqB t
        simp only [pair,top] at p q
        cases b <;> simp only [out,Bool.false_eq_true,↓reduceIte] <;> omega

private theorem zero_mem (n k : Nat) : 0 ∈ Terminal.monomials n k := by
  induction n generalizing k with
  | zero => simp [Terminal.monomials]
  | succ n ih =>
    cases k with
    | zero => simp [Terminal.monomials]
    | succ k => exact List.mem_append_left _ (ih _)

private theorem one_mem (n : Nat) : 1 ∈ Terminal.monomials (n+1) 1 := by
  induction n with
  | zero => decide
  | succ n ih => exact List.mem_append_left _ ih

private theorem extend_mask (n k m : Nat) (hm : m ∈ Terminal.monomials n k) :
    2*m ∈ Terminal.monomials (n+1) k ∧ 2*m+1 ∈ Terminal.monomials (n+1) (k+1) := by
  induction n generalizing k m with
  | zero =>
    have z : m=0 := by simpa [Terminal.monomials] using hm
    subst m; exact ⟨zero_mem _ _,List.mem_append_right _ (List.mem_map.mpr ⟨0,zero_mem _ _,rfl⟩)⟩
  | succ n ih =>
    cases k with
    | zero =>
      have z : m=0 := by simpa [Terminal.monomials] using hm
      subst m; exact ⟨zero_mem _ _,one_mem _⟩
    | succ k =>
      rcases List.mem_append.mp hm with lo|hi
      · obtain ⟨a,b⟩ := ih _ _ lo
        exact ⟨List.mem_append_left _ a,List.mem_append_left _ b⟩
      · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hi
        obtain ⟨a,b⟩ := ih _ _ hp
        constructor
        · exact List.mem_append_right _ (List.mem_map.mpr ⟨_,a,by simp [Nat.pow_succ]; omega⟩)
        · exact List.mem_append_right _ (List.mem_map.mpr ⟨_,b,by simp [Nat.pow_succ]; omega⟩)

/-- Relate the low-bit-first masks to the high-bit-first catalogue enumeration. -/
theorem mask_covered (n k m : Nat) (hm : m ∈ masks n (k+1)) : m ∈ Terminal.monomials n k := by
  induction n generalizing m k with
  | zero => simpa [masks,Terminal.monomials] using hm
  | succ n ih =>
    rcases List.mem_append.mp hm with h|h
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
      exact (extend_mask n k _ (ih _ _ hp)).1
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
      cases k with
      | zero => simp [masks] at hp
      | succ k => exact (extend_mask n k _ (ih _ _ hp)).2

theorem lift_cubic14 (f : Cube 14 → Int)
    (test : ∀ m ∈ Terminal.monomials 14 3, total 14 (fun t => f t * monomial 14 m t)%2 = 0) :
    ∃ g : Cube 14 → Int, Divisible 16 g ∧ ∀ t, g t%2 = f t%2 := by
  apply lift_moments 14 4 f
  intro m hm
  exact test _ (mask_covered 14 3 m hm)

end Walsh64.MomentLift
