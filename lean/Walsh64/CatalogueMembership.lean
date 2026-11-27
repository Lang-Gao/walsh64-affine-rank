import Walsh64.CapEightCatalogue
import Walsh64.PlaneRank

namespace Walsh64.CatalogueMembership

open Terminal

theorem binary (n) (xs : List Nat) (p : Cube n) : indicator n xs p = 0 ∨ indicator n xs p = 1 := by
  induction n generalizing xs with
  | zero => simp only [indicator]; split <;> decide
  | succ n ih => exact ih _ p.2

theorem mem_bits (n) (xs : List Nat) (p : Cube n) :
    indicator n xs p = 1 ↔ p ∈ xs.map (bits n) := by
  induction n generalizing xs with
  | zero => cases p; cases xs <;> simp [indicator,bits]
  | succ n ih =>
    obtain ⟨b,p⟩ := p
    simp only [indicator,ih,List.mem_map,List.mem_filter,beq_iff_eq,bits,Prod.mk.injEq]
    constructor
    · rintro ⟨_,⟨v,⟨hv,rfl⟩,rfl⟩,eq⟩
      exact ⟨v,hv,congrArg (fun x : Cube n => (v.testBit 0,x)) eq⟩
    · rintro ⟨v,hv,eq⟩
      cases eq
      exact ⟨v/2,⟨v,⟨hv,rfl⟩,rfl⟩,rfl⟩

theorem indicator_eq (n) (xs : List Nat) (p : Cube n) :
    indicator n xs p = if p ∈ xs.map (bits n) then 1 else 0 := by
  split <;> rename_i h
  · exact (mem_bits _ _ _).2 h
  · exact (binary _ _ _).resolve_right (fun e => h ((mem_bits _ _ _).1 e))

private theorem sparse_sum {n} (ps : List (Cube n)) (nd : ps.Nodup) (w : Cube n → Int) :
    total n (fun t => if t ∈ ps then w t else 0) = (ps.map w).sum := by
  induction ps with
  | nil => simp [total_zero]
  | cons p ps ih =>
    obtain ⟨hn,nd⟩ := List.nodup_cons.mp nd
    have eq (t : Cube n) : (if t ∈ p::ps then w t else 0) =
        w p*indicatorAt p t + (if t ∈ ps then w t else 0) := by
      by_cases e : t = p
      · subst t; simp [indicatorAt,hn]
      · simp [indicatorAt,e]
    rw [funext eq,total_add,total_mul,indicator_total,ih nd]
    simp

theorem weighted_sum {n} {xs : List Nat} (nd : (xs.map (bits n)).Nodup) (w : Cube n → Int) :
    total n (fun t => indicator n xs t * w t) = (xs.map fun v => w (bits n v)).sum := by
  have eq (t) : indicator n xs t * w t = if t ∈ xs.map (bits n) then w t else 0 := by
    rw [indicator_eq]; split <;> simp
  rw [funext eq,sparse_sum _ nd,List.map_map]; rfl

theorem weight {n} {xs : List Nat} (nd : (xs.map (bits n)).Nodup) :
    total n (indicator n xs) = (xs.length : Int) := by
  have h := weighted_sum nd (fun _ => (1:Int))
  simp only [Int.mul_one] at h
  rw [h]; clear h nd
  induction xs with
  | nil => rfl
  | cons p ps ih => simp only [List.map_cons,List.sum_cons,List.length_cons,Int.natCast_add,ih]; omega

theorem bits_xor (n a b : Nat) :
    bits n (a ^^^ b) = vxor n (bits n a) (bits n b) := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih => simp only [bits,vxor,Nat.testBit_xor,Nat.xor_div_two,ih]

private theorem char_add (n) (a b y : Cube n) :
    character n (vxor n a b) y = character n a y * character n b y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a,u⟩ := a; obtain ⟨b,v⟩ := b; obtain ⟨c,y⟩ := y
    cases a <;> cases b <;> cases c <;> simp [vxor,character,ih,Int.neg_mul,Int.mul_neg]

private theorem bits_zero (n) : bits n 0 = origin n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [bits,origin,ih]

private theorem detects (n) (y : Cube n)
    (h : ∀ i : Fin n, character n (bits n (2^i.val)) y = 1) : y = origin n := by
  induction n with
  | zero => cases y; rfl
  | succ n ih =>
    obtain ⟨b,y⟩ := y
    have first := h ⟨0,by omega⟩
    simp only [Nat.pow_zero,bits,show (1:Nat).testBit 0 = true by decide,show 1/2=0 by decide,character,Bool.true_and,bits_zero,PlaneRank.char_zero] at first
    cases b
    · change (false,y) = (false,origin n)
      apply congrArg (fun r : Cube n => (false,r))
      apply ih y
      intro i
      have v := h ⟨i.val+1,by omega⟩
      simpa [bits,character,Nat.pow_succ] using v
    · contradiction

theorem full_of_basis {n} {xs : List Nat}
    (bs : ∀ i : Fin n, DifferenceSpan xs (2^i.val)) : FullAffine n (indicator n xs) := by
  intro y k constant
  have triv (p : Nat) (hp : DifferenceSpan xs p) : character n (bits n p) y = 1 := by
    induction hp with
    | zero => rw [bits_zero,PlaneRank.char_zero]
    | pair hp hq =>
      have cn (p) (h : p ∈ xs) : character n (bits n p) y = k :=
        constant _ (by rw [(mem_bits _ _ _).2 (List.mem_map.mpr ⟨p,h,rfl⟩)]; decide)
      rw [bits_xor,char_add,cn _ hp,cn _ hq]
      rcases (show k = 1 ∨ k = -1 by rw [← cn _ hp]; exact character_sign _ _ _) with h|h <;> rw [h] <;> decide
    | add _ _ ih jh => rw [bits_xor,char_add,ih,jh]; decide
  exact detects n y (fun i => triv _ (bs i))

theorem mono_bits (n m x : Nat) (hm : m < 2^n) :
    monomial n m (bits n x) = (if x &&& m = m then (1:Int) else 0) := by
  induction n generalizing m x with
  | zero => have z : m = 0 := by simpa using hm
            subst m; simp [bits,monomial]
  | succ n ih =>
    have b : m / 2 < 2^n := by rw [Nat.pow_succ] at hm; omega
    simp only [bits,monomial,ih _ _ b]
    have half := @Nat.and_div_two x m
    have low := @Nat.and_mod_two_eq_one x m
    simp only [Nat.testBit_zero,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not]
    have iff : x &&& m = m ↔ (¬ (m % 2 = 1 ∧ ¬ x % 2 = 1)) ∧ x / 2 &&& m / 2 = m / 2 := by
      constructor
      · intro eq
        have eqLow := congrArg (· % 2) eq
        have eqHi := congrArg (· / 2) eq
        omega
      · rintro ⟨ok,high⟩
        by_cases a : x % 2 = 1 <;> by_cases b : m % 2 = 1 <;>
          by_cases c : (x &&& m) % 2 = 1 <;> omega
    by_cases hit : m % 2 = 1 ∧ ¬x % 2 = 1 <;> simp [iff,hit]

theorem sum_tests (xs : List Nat) (pred : Nat → Bool) :
    (xs.map (fun p => if pred p then (1:Int) else 0)).sum = (xs.countP pred : Int) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases k : pred a <;> simp [k,List.sum_cons,List.countP_cons,ih] <;> omega

theorem moment_total {n xs} (nd : (xs.map (bits n)).Nodup) {m} (hm : m < 2^n) :
    total n (fun t => indicator n xs t * monomial n m t) =
      (xs.countP (fun p => p &&& m == m) : Int) := by
  rw [weighted_sum nd]
  have eq (v : Nat) : monomial n m (bits n v) = if v &&& m == m then (1:Int) else 0 := by
    simpa only [beq_iff_eq] using mono_bits n m v hm
  rw [funext eq,sum_tests]

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

private theorem nd13 (m : Model) : ((points m).map (bits 13)).Nodup := by cases m <;> decide
private theorem masks13 : (monomials 13 3).all (fun k => decide (k < 2^13)) = true := by decide

theorem sector13 (m : Model) : Sector48 (support m) := by
  refine ⟨binary _ _, (weight (nd13 m)).trans ?_,full_of_basis (coordinate_span m),?_⟩
  · rw [(size_and_distinct m).1]; decide
  · intro mask hm
    change total 13 (fun t => indicator 13 (points m) t * monomial 13 mask t) % 2 = 0
    have bound : mask < 2^13 := by simpa using List.all_eq_true.mp masks13 mask hm
    rw [moment_total (nd13 m) bound]
    have e := moments m mask hm
    unfold moment at e
    omega

def Sector14 (s : Cube 14 → Int) : Prop :=
  (∀ t, s t = 0 ∨ s t = 1) ∧ total 14 s = 48 ∧ FullAffine 14 s ∧
    ∀ mask ∈ monomials 14 3, total 14 (fun t => s t * monomial 14 mask t) % 2 = 0

private theorem nd14 : (threeFlats.map (bits 14)).Nodup := by decide
private theorem masks14 : (monomials 14 3).all (fun k => decide (k < 2^14)) = true := by decide

theorem sector14 : Sector14 CapEightCatalogue.representative := by
  refine ⟨binary _ _, (weight nd14).trans ?_,full_of_basis CapEightCatalogue.affine_span,?_⟩
  · rw [CapEightCatalogue.size_and_distinct.1]; decide
  · intro mask hm
    have bound : mask < 2^14 := by simpa using List.all_eq_true.mp masks14 mask hm
    rw [moment_total nd14 bound]
    have e : threeFlats.countP (fun p => p &&& mask == mask) % 2 = 0 := by
      simpa using List.all_eq_true.mp CapEightCatalogue.moments mask hm
    omega

end Walsh64.CatalogueMembership
