import Walsh64.MomentLift

namespace Walsh64.ReedMuller

/-- Integer multilinear coefficient at a monomial with incidence vector v.
Its residue modulo two is the algebraic-normal-form coefficient. -/
def coefficient : (n : Nat) → (Cube n → Int) → Cube n → Int
  | 0, f, _ => f ()
  | n+1, f, (false,v) => coefficient n (fun t => f (false,t)) v
  | n+1, f, (true,v) => coefficient n (fun t => f (true,t) - f (false,t)) v

/-- Evaluation of the multilinear expansion, splitting off its first variable. -/
def evaluate : (n : Nat) → (Cube n → Int) → Cube n → Int
  | 0, f, _ => f ()
  | n+1, f, (false,t) => evaluate n (fun v => f (false,v)) t
  | n+1, f, (true,t) => evaluate n (fun v => f (false,v)) t + evaluate n (fun v => f (true,v)) t

theorem reconstruction (n) (f : Cube n → Int) (x : Cube n) :
    evaluate n (coefficient n f) x = f x := by
  induction n with
  | zero => cases x; rfl
  | succ n ih =>
    obtain ⟨b,t⟩ := x
    cases b <;> simp [evaluate,coefficient,ih] <;> omega

def missing : (n : Nat) → Cube n → Nat
  | 0, _ => 0
  | n+1, (b,v) => (if b then 0 else 1) + missing n v

/-- Vanishing of all ANF coefficients of degree strictly above n-h;
this also defines the zero code when h exceeds n. -/
def DegreeBound (n h : Nat) (f : Cube n → Int) : Prop :=
  ∀ v, missing n v < h → coefficient n f v % 2 = 0

def Moments (n h : Nat) (f : Cube n → Int) : Prop :=
  ∀ m ∈ MomentLift.masks n h, total n (fun t => f t * monomial n m t) % 2 = 0

private theorem linear_sub (n) (a b : Cube n → Int) (x : Cube n) :
    coefficient n (fun t => a t-b t) x = coefficient n a x - coefficient n b x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨u,x⟩ := x
    cases u
    · exact ih _ _ _
    · change coefficient n (fun v => (a (true,v)-b (true,v))-(a (false,v)-b (false,v))) x = _
      have swap (v : Cube n) : (a (true,v)-b (true,v))-(a (false,v)-b (false,v)) =
          (a (true,v)-a (false,v))-(b (true,v)-b (false,v)) := by omega
      rw [funext swap,ih]; rfl

private theorem linear_add (n) (a b : Cube n → Int) (x : Cube n) :
    coefficient n (fun t => a t+b t) x = coefficient n a x + coefficient n b x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨u,x⟩ := x
    cases u
    · exact ih _ _ _
    · change coefficient n (fun v => (a (true,v)+b (true,v))-(a (false,v)+b (false,v))) x = _
      have swap (v : Cube n) : (a (true,v)+b (true,v))-(a (false,v)+b (false,v)) =
          (a (true,v)-a (false,v))+(b (true,v)-b (false,v)) := by omega
      rw [funext swap,ih]; rfl

private theorem even_step (n m) (f : Cube (n+1) → Int) :
    total (n+1) (fun t => f t * monomial (n+1) (2*m) t) =
      total n (fun t => (f (false,t)+f (true,t))*monomial n m t) := by
  have hb : (2*m).testBit 0 = false := Nat.mod_two_eq_zero_iff_testBit_zero.mp (by omega)
  have hd : (2*m)/2=m := by omega
  simp [total,monomial,hb,hd,Int.add_mul,total_add]

private theorem odd_step (n m) (f : Cube (n+1) → Int) :
    total (n+1) (fun t => f t * monomial (n+1) (2*m+1) t) =
      total n (fun t => f (true,t)*monomial n m t) := by
  have hb : (2*m+1).testBit 0 = true := Nat.mod_two_eq_one_iff_testBit_zero.mp (by omega)
  have hd : (2*m+1)/2=m := by omega
  simp [total,monomial,hb,hd,total_zero]

private theorem moment_step (n h) (f : Cube (n+1) → Int) :
    Moments (n+1) (h+1) f ↔
    Moments n (h+1) (fun t => f (false,t)+f (true,t)) ∧ Moments n h (fun t => f (true,t)) := by
  constructor
  · intro all
    exact ⟨fun m hm => (even_step n m f) ▸ all _ (List.mem_append_left _ (List.mem_map.mpr ⟨m,hm,rfl⟩)),
      fun m hm => (odd_step n m f) ▸ all _ (List.mem_append_right _ (List.mem_map.mpr ⟨m,hm,rfl⟩))⟩
  · intro ⟨e,o⟩ j hj
    rw [MomentLift.masks] at hj
    rcases List.mem_append.mp hj with he|ho
    · obtain ⟨m,hm,rfl⟩ := List.mem_map.mp he
      rw [even_step]; exact e m hm
    · obtain ⟨m,hm,rfl⟩ := List.mem_map.mp ho
      rw [odd_step]; exact o m hm

/-- Reed–Muller duality in the form used by the published census. -/
theorem moments_iff_degree (n h) (f : Cube n → Int) :
    Moments n h f ↔ DegreeBound n h f := by
  induction n generalizing h with
  | zero =>
    cases h <;> simp [Moments,DegreeBound,MomentLift.masks,coefficient,missing,total,monomial]
    exact ⟨fun h _ => h, fun h => h ()⟩
  | succ n ih =>
    cases h with
    | zero => simp [Moments,DegreeBound,MomentLift.masks]
    | succ h =>
      rw [moment_step,ih,ih]
      constructor
      · rintro ⟨hs,ht⟩ ⟨b,v⟩ hv
        cases b
        · have low : missing n v < h := by change 1 + missing n v < h+1 at hv; omega
          have a := hs v (by omega); rw [linear_add] at a
          have b := ht v low
          change coefficient n (fun t => f (false,t)) v %2=0
          omega
        · have low : missing n v < h+1 := by simpa [missing] using hv
          have a := hs v low; rw [linear_add] at a
          change coefficient n (fun t => f (true,t) - f (false,t)) v %2 = 0
          rw [linear_sub]; omega
      · intro both
        constructor
        · intro v low
          have a := both (true,v) (by simpa [missing] using low)
          change coefficient n (fun t => f (true,t)-f (false,t)) v %2=0 at a
          rw [linear_sub] at a; rw [linear_add]; omega
        · intro v low
          have a := both (false,v) (by change 1 + missing n v < h+1; omega)
          have b := both (true,v) (by simp [missing]; omega)
          change coefficient n (fun t => f (false,t)) v %2=0 at a
          change coefficient n (fun t => f (true,t)-f (false,t)) v %2=0 at b
          rw [linear_sub] at b; omega

/-- A cube indicator satisfying the project's cubic moment tests is a
codeword of RM(n-4,n), in exactly the parameter used for the catalogue. -/
theorem degree_of_cubic {n} {s : Cube n → Int}
    (h : ∀ m ∈ Terminal.monomials n 3, total n (fun t => s t*monomial n m t)%2=0) :
    DegreeBound n 4 s :=
  (moments_iff_degree n 4 s).mp (fun m hm => h m (MomentLift.mask_covered n 3 m hm))

end Walsh64.ReedMuller
