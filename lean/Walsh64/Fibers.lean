import Walsh64.Quotients

namespace Walsh64

def total : (n : Nat) → (Cube n → Int) → Int
  | 0, g => g ()
  | n+1, g => total n (fun t => g (false,t)) + total n (fun t => g (true,t))

theorem total_add (n) (f g : Cube n → Int) :
    total n (fun t => f t + g t) = total n f + total n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total, ih]; omega

theorem total_mul (n) (c : Int) (f : Cube n → Int) :
    total n (fun t => c * f t) = c * total n f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total, ih, Int.mul_add]

theorem total_zero (n) : total n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [total, ih]

theorem energy_sum (n) (f : Cube n → Int) :
    energy n f = total n (fun t => f t * f t) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [energy, total, ih]

def atMag (a v : Int) : Int := if v = a ∨ v = -a then 1 else 0
def countMag (n) (a : Int) (f : Cube n → Int) := total n (fun t => atMag a (f t))
def pairsAt (n) (a : Int) (f : Cube (n+1) → Int) :=
  total n (fun t => atMag a (f (false,t)) * atMag a (f (true,t)))

def signedOrZero (v : Int) : Prop := v = 0 ∨ v = 1 ∨ v = -1
def doubled (v : Int) : Prop := v = 2 ∨ v = -2

private theorem count_on_fibers (n) (a : Int) (f : Cube (n+1) → Int) :
    countMag (n+1) a f = total n (fun t => atMag a (f (false,t)) + atMag a (f (true,t))) := by
  exact (total_add n _ _).symm

private theorem singleton_identity (n) (f : Cube (n+1) → Int) (b : Bool)
    (hf : ∀ t, (signedOrZero (f (false,t)) ∧ signedOrZero (f (true,t))) ∨
                  (doubled (f (false,t)) ∧ doubled (f (true,t)))) :
    countMag (n+1) 1 f = countMag n 1 (fold n f b) + 2*pairsAt n 1 f := by
  rw [count_on_fibers]
  unfold countMag pairsAt
  rw [← total_mul, ← total_add]
  apply congrArg (total n); funext t
  rcases hf t with ⟨hl,hr⟩ | ⟨hl,hr⟩
  · rcases hl with hl|hl|hl <;> rcases hr with hr|hr|hr <;> cases b <;>
      simp [fold, hl, hr, atMag]
  · rcases hl with hl|hl <;> rcases hr with hr|hr <;> cases b <;>
      simp [fold, hl, hr, atMag]

private theorem branch_energy (n) (f : Cube (n+1) → Int) (b : Bool)
    (hf : ∀ t, (signedOrZero (f (false,t)) ∧ signedOrZero (f (true,t))) ∨
                  (doubled (f (false,t)) ∧ doubled (f (true,t)))) :
    energy n (fold n f b) = countMag n 1 (fold n f b) +
      4*countMag n 2 (fold n f b) + 16*countMag n 4 (fold n f b) := by
  rw [energy_sum]; unfold countMag
  rw [← total_mul, ← total_mul, ← total_add, ← total_add]
  apply congrArg (total n); funext t
  rcases hf t with ⟨hl,hr⟩ | ⟨hl,hr⟩
  · rcases hl with hl|hl|hl <;> rcases hr with hr|hr|hr <;> cases b <;>
      simp [fold, hl, hr, atMag]
  · rcases hl with hl|hl <;> rcases hr with hr|hr <;> cases b <;>
      simp [fold, hl, hr, atMag]

/-- The numbers here are counts on actual coefficient arrays. The only
analytic assumptions are signed input coefficients and constant square 64.
The number of original nonzero coefficients also follows from those. -/
theorem first_fold (n) (f : Cube (n+1) → Int)
    (signed : ∀ t, signedOrZero (f t)) (flat : ∀ x, walsh (n+1) f x * walsh (n+1) f x = 64)
    (b : Bool) :
    countMag (n+1) 1 f = 64 ∧
    countMag n 1 (fold n f b) + 2*pairsAt n 1 f = 64 ∧
    2*countMag n 2 (fold n f b) = pairsAt n 1 f := by
  have hf t := Or.inl (b := doubled (f (false,t)) ∧ doubled (f (true,t)))
    (And.intro (signed (false,t)) (signed (true,t)))
  have h₁ := singleton_identity n f b hf
  have h₂ := branch_energy n f b hf
  have h₃ := fold_energy n f 64 flat b
  have h₄ := flat_energy (n+1) f 64 flat
  have hs : energy (n+1) f = countMag (n+1) 1 f := by
    rw [energy_sum]; apply congrArg (total (n+1)); funext t
    rcases signed t with h|h|h <;> simp [h, atMag]
  have hz : countMag n 4 (fold n f b) = 0 := by
    unfold countMag; rw [← total_zero n]; apply congrArg (total n); funext t
    rcases signed (false,t) with a|a|a <;> rcases signed (true,t) with c|c|c <;>
      cases b <;> simp [fold, a, c, atMag]
  omega

/-- An aligned pair of doubles can be active on one side and inactive
on the other. Given their respective quadruple counts, the rest of the
second-quotient table follows from actual fiber counts and flatness. -/
theorem second_fold (n) (f : Cube (n+1) → Int) (act : Bool)
    (hf : ∀ t, (signedOrZero (f (false,t)) ∧ signedOrZero (f (true,t))) ∨
                  (doubled (f (false,t)) ∧ doubled (f (true,t))))
    (flat : ∀ x, walsh (n+1) f x * walsh (n+1) f x = 64)
    (single : countMag (n+1) 1 f = 56)
    (ha : countMag n 4 (fold n f act) = 1) (hi : countMag n 4 (fold n f (!act)) = 0) :
    countMag n 1 (fold n f act) = 56 - 2*pairsAt n 1 f ∧
    countMag n 1 (fold n f (!act)) = 56 - 2*pairsAt n 1 f ∧
    2*countMag n 2 (fold n f act) = pairsAt n 1 f - 4 ∧
    2*countMag n 2 (fold n f (!act)) = pairsAt n 1 f + 4 := by
  have h₁ := singleton_identity n f act hf
  have h₂ := singleton_identity n f (!act) hf
  have h₃ := branch_energy n f act hf
  have h₄ := branch_energy n f (!act) hf
  have h₅ := fold_energy n f 64 flat act
  have h₆ := fold_energy n f 64 flat (!act)
  omega

end Walsh64
