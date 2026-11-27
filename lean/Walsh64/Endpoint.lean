import Std

/-! A recursive spectral witness. The ambient is explicitly a product of
binary coordinates. Full affine span is expressed by the dual criterion:
the only linear form constant on all frequencies is the zero form. -/
namespace Walsh64.Endpoint

def Ambient : Nat → Type
  | 0 => Unit
  | n+1 => Ambient n × Ambient n × Bool × Bool

instance ambientEq : (n : Nat) → DecidableEq (Ambient n)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | n+1 => let _ := ambientEq n; inferInstanceAs (DecidableEq (Ambient n × Ambient n × Bool × Bool))

def dim : Nat → Nat
  | 0 => 0
  | n+1 => 2 * dim n + 2

def zero : (n : Nat) → Ambient n
  | 0 => ()
  | n+1 => (zero n, zero n, false, false)

def Slot : Nat → Type
  | 0 => Unit
  | n+1 => Bool × Bool × Slot n

def allSlots : (n : Nat) → List (Slot n)
  | 0 => [()]
  | n+1 => [false,true].flatMap fun a =>
      [false,true].flatMap fun b => (allSlots n).map (fun i => (a,b,i))

def baseSlot : (n : Nat) → Slot n
  | 0 => ()
  | n+1 => (false, false, baseSlot n)

def freq : (n : Nat) → Slot n → Ambient n
  | 0, _ => ()
  | n+1, (false,b,i) => (freq n i, zero n, false, b)
  | n+1, (true,b,i) => (zero n, freq n i, true, b)

def dot : (n : Nat) → Ambient n → Ambient n → Bool
  | 0, _, _ => false
  | n+1, (p,q,a,b), (x,y,u,t) => dot n p x ^^ dot n q y ^^ (a && u) ^^ (b && t)

def sgn (b : Bool) : Int := if b then -1 else 1

def signBit : (n : Nat) → Slot n → Bool
  | 0, _ => false
  | n+1, (a,b,i) => signBit n i ^^ (a && b)

def eval (n) (x : Ambient n) : Int :=
  ((allSlots n).map (fun i => sgn (signBit n i ^^ dot n (freq n i) x))).sum

theorem dot_zero (n) (x : Ambient n) : dot n (zero n) x = false := by
  induction n with
  | zero => rfl
  | succ n ih => obtain ⟨x,y,u,t⟩ := x; simp [zero, dot, ih]

theorem freq_base (n) : freq n (baseSlot n) = zero n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [baseSlot, freq, zero, ih]

theorem detects (n) (x : Ambient n)
    (h : ∀ i, dot n (freq n i) x = false) : x = zero n := by
  induction n with
  | zero => cases x; rfl
  | succ n ih =>
    obtain ⟨x,y,u,t⟩ := x
    have hu := h (true,false,baseSlot n)
    have ht := h (false,true,baseSlot n)
    simp [freq, dot, freq_base, dot_zero] at hu ht
    subst u; subst t
    have hx := ih x (fun i => by simpa [freq, dot, dot_zero] using h (false,false,i))
    have hy := ih y (fun i => by simpa [freq, dot, dot_zero] using h (true,false,i))
    subst x; subst y; rfl

theorem full_affine_span (n) (x : Ambient n) (c : Bool)
    (h : ∀ i, dot n (freq n i) x = c) : x = zero n := by
  have hb := h (baseSlot n)
  rw [freq_base, dot_zero] at hb
  exact detects n x (fun i => (h i).trans hb.symm)

theorem all_mem (n) (i : Slot n) : i ∈ allSlots n := by
  induction n with
  | zero => cases i; simp [allSlots]
  | succ n ih =>
    obtain ⟨a,b,i⟩ := i
    cases a <;> cases b <;> simp [allSlots, ih]

private theorem sum_flip (xs : List α) (phase : α → Bool) (b : Bool) :
    (xs.map (fun i => sgn (phase i ^^ b))).sum =
    (if b then -((xs.map (fun i => sgn (phase i))).sum) else
      (xs.map (fun i => sgn (phase i))).sum) := by
  induction xs with
  | nil => cases b <;> rfl
  | cons a xs ih =>
    cases b <;> cases hp : phase a <;>
      simp [sgn, List.sum_cons, hp] at ih ⊢ <;> omega

private theorem sum_append (xs ys : List Int) : (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.sum_cons, ih, Int.add_assoc]

private theorem eval_step (n) (x y : Ambient n) (u t : Bool) :
    eval (n+1) (x,y,u,t) = if t then (if u then -2 * eval n y else 2 * eval n y)
                                  else 2 * eval n x := by
  simp only [eval, allSlots, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.map_append, sum_append, List.map_map, Function.comp_def,
    signBit, freq, dot, dot_zero]
  cases u <;> cases t <;>
    simp only [Bool.false_and, Bool.true_and, Bool.and_false, Bool.and_true,
      Bool.xor_false, Bool.false_xor, Bool.xor_true, Bool.true_xor,
      Bool.not_not, Bool.xor_not, Bool.not_xor, ↓reduceIte, Bool.false_eq_true] <;>
    first | rfl | omega | (
      have flip (z : Ambient n) := sum_flip (allSlots n)
        (fun i => signBit n i ^^ dot n (freq n i) z) true
      simp only [Bool.xor_true, ↓reduceIte] at flip
      try rw [flip]
      try rw [flip]
      omega)

theorem flat (n) (x : Ambient n) :
    eval n x = (2:Int)^n ∨ eval n x = -(2:Int)^n := by
  induction n with
  | zero => left; rfl
  | succ n ih =>
    obtain ⟨x,y,u,t⟩ := x
    rw [eval_step, Int.pow_succ]
    cases t <;> cases u <;> have hx := ih x <;> have hy := ih y <;>
      simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

theorem distinct64 :
    let pts := (allSlots 3).map (freq 3)
    pts.length = 64 ∧ pts.Nodup := by decide

theorem dimension14 : dim 3 = 14 := rfl

theorem amplitude8 (x : Ambient 3) : eval 3 x = 8 ∨ eval 3 x = -8 := flat 3 x

end Walsh64.Endpoint
