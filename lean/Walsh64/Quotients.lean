import Walsh64.Fourier

namespace Walsh64

theorem walsh_sub (n) (f g : Cube n → Int) (x : Cube n) :
    walsh n (fun t => f t - g t) x = walsh n f x - walsh n g x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨b,x⟩ := x
    cases b <;> simp only [walsh, Bool.false_eq_true, ↓reduceIte] <;>
      rw [ih (fun t => f (false,t)) (fun t => g (false,t)),
          ih (fun t => f (true,t)) (fun t => g (true,t))] <;> omega

def fold (n) (f : Cube (n+1) → Int) (b : Bool) (t : Cube n) : Int :=
  if b then f (false,t) - f (true,t) else f (false,t) + f (true,t)

/-- Folding the coefficient fibers computes the Walsh transform on either
dual hyperplane of the leading coordinate. This can be iterated. -/
theorem walsh_fold (n) (f : Cube (n+1) → Int) (b : Bool) (x : Cube n) :
    walsh n (fold n f b) x = walsh (n+1) f (b,x) := by
  cases b
  · exact walsh_add n _ _ x
  · exact walsh_sub n _ _ x

theorem flat_fold (n) (f : Cube (n+1) → Int) (a : Int)
    (flat : ∀ x, walsh (n+1) f x * walsh (n+1) f x = a) (b : Bool) (x : Cube n) :
    walsh n (fold n f b) x * walsh n (fold n f b) x = a := by
  rw [walsh_fold]; exact flat (b,x)

def energy : (n : Nat) → (Cube n → Int) → Int
  | 0, f => f () * f ()
  | n+1, f => energy n (fun t => f (false,t)) + energy n (fun t => f (true,t))

theorem corr_origin (n) (f : Cube n → Int) :
    corr n f f (origin n) = energy n f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [origin, corr, energy, Bool.not_false, ih]

theorem spike_origin (n) (a : Int) : spike n a (origin n) = a := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem flat_energy (n) (f : Cube n → Int) (a : Int)
    (flat : ∀ x, walsh n f x * walsh n f x = a) : energy n f = a := by
  have h := walsh_injective n (corr n f f) (spike n a)
    (fun x => (walsh_corr n f f x).trans ((flat x).trans (walsh_spike n a x).symm)) (origin n)
  rwa [corr_origin, spike_origin] at h

theorem fold_energy (n) (f : Cube (n+1) → Int) (a : Int)
    (flat : ∀ x, walsh (n+1) f x * walsh (n+1) f x = a) (b : Bool) :
    energy n (fold n f b) = a := flat_energy n _ a (flat_fold n f a flat b)

/-- A freely toggleable contribution is zero or has the whole amplitude. -/
theorem toggle8 (u v : Int) (hp : u + v = 8 ∨ u + v = -8)
    (hm : u - v = 8 ∨ u - v = -8) :
    (u = 0 ∧ (v = 8 ∨ v = -8)) ∨ (v = 0 ∧ (u = 8 ∨ u = -8)) := by omega

/-- If the original branch is flat, restricting frequencies to the high
half produces sums divisible by eight. Further differences give the
degree-two and degree-three moment divisibilities. Coordinates are
displayed first in the desired order. -/
theorem moment_one (n) (f : Cube (n+1) → Int)
    (flat : ∀ x, walsh (n+1) f x = 8 ∨ walsh (n+1) f x = -8) (x : Cube n) :
    walsh n (fun t => f (true,t)) x % 8 = 0 := by
  have a := flat (false,x)
  have b := flat (true,x)
  simp only [walsh, Bool.false_eq_true, ↓reduceIte] at a b
  omega

theorem moment_two (n) (f : Cube (n+2) → Int)
    (flat : ∀ x, walsh (n+2) f x = 8 ∨ walsh (n+2) f x = -8) (x : Cube n) :
    walsh n (fun t => f (true,true,t)) x % 4 = 0 := by
  have a := moment_one (n+1) f flat (false,x)
  have b := moment_one (n+1) f flat (true,x)
  simp only [walsh, Bool.false_eq_true, ↓reduceIte] at a b
  omega

theorem moment_three (n) (f : Cube (n+3) → Int)
    (flat : ∀ x, walsh (n+3) f x = 8 ∨ walsh (n+3) f x = -8) (x : Cube n) :
    walsh n (fun t => f (true,true,true,t)) x % 2 = 0 := by
  have a := moment_two (n+1) f flat (false,x)
  have b := moment_two (n+1) f flat (true,x)
  simp only [walsh, Bool.false_eq_true, ↓reduceIte] at a b
  omega

/-- Parseval on the two restrictions of the first quotient. -/
theorem first_branch_counts (t single plus minus : Nat)
    (hf : single + 2*t = 64) (hp : single + 4*plus = 64)
    (hm : single + 4*minus = 64) :
    plus = minus ∧ t = 2*plus ∧ (t = 4 → single = 56 ∧ plus = 2) := by omega

/-- Parseval on the second quotient and the bound on the two lifted directions. -/
theorem second_branch_counts (k single active inactive : Nat)
    (hf : single + 2*k = 56) (ha : single + 4*active + 16 = 64)
    (hi : single + 4*inactive = 64) (liftBound : k + 4 ≤ 12) :
    (k = 4 ∧ single = 48 ∧ active = 0 ∧ inactive = 4) ∨
    (k = 6 ∧ single = 44 ∧ active = 1 ∧ inactive = 5) ∨
    (k = 8 ∧ single = 40 ∧ active = 2 ∧ inactive = 6) := by omega

end Walsh64
