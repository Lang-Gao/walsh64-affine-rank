import Std

/-! Walsh transform and integer autocorrelation on a finite binary cube.
The first coordinate of a nonzero difference which is true chooses one
endpoint of each unordered pair, so there is no division modulo two. -/
namespace Walsh64

def Cube : Nat → Type
  | 0 => Unit
  | n+1 => Bool × Cube n

instance cubeEq : (n : Nat) → DecidableEq (Cube n)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | n+1 => let _ := cubeEq n; inferInstanceAs (DecidableEq (Bool × Cube n))

def origin : (n : Nat) → Cube n
  | 0 => ()
  | n+1 => (false, origin n)

def walsh : (n : Nat) → (Cube n → Int) → Cube n → Int
  | 0, f, _ => f ()
  | n+1, f, (b, x) =>
    let l := walsh n (fun t => f (false, t)) x
    let r := walsh n (fun t => f (true, t)) x
    if b then l - r else l + r

def corr : (n : Nat) → (Cube n → Int) → (Cube n → Int) → Cube n → Int
  | 0, f, g, _ => f () * g ()
  | n+1, f, g, (b, d) =>
    corr n (fun x => f (false, x)) (fun x => g (b, x)) d +
    corr n (fun x => f (true, x)) (fun x => g (!b, x)) d

theorem corr_symm (n) (f g : Cube n → Int) (d : Cube n) :
    corr n f g d = corr n g f d := by
  induction n with
  | zero => exact Int.mul_comm _ _
  | succ n ih =>
    obtain ⟨b, d⟩ := d
    cases b <;> simp only [corr, Bool.not_false, Bool.not_true] <;>
      rw [ih (fun x => f (false, x)), ih (fun x => f (true, x))] <;> omega

theorem walsh_add (n) (f g : Cube n → Int) (x : Cube n) :
    walsh n (fun t => f t + g t) x = walsh n f x + walsh n g x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨b, x⟩ := x
    cases b <;> simp only [walsh, Bool.false_eq_true, ↓reduceIte] <;>
      rw [ih (fun t => f (false, t)) (fun t => g (false, t)),
          ih (fun t => f (true, t)) (fun t => g (true, t))] <;> omega

theorem walsh_corr (n) (f g : Cube n → Int) (x : Cube n) :
    walsh n (corr n f g) x = walsh n f x * walsh n g x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨b, x⟩ := x
    cases b <;> simp only [walsh, corr, Bool.false_eq_true, ↓reduceIte,
      Bool.not_true, Bool.not_false, walsh_add, ih, Int.mul_add, Int.add_mul,
      Int.mul_sub, Int.sub_mul] <;> omega

theorem walsh_injective (n) (f g : Cube n → Int)
    (h : ∀ x, walsh n f x = walsh n g x) : ∀ d, f d = g d := by
  induction n with
  | zero => intro d; cases d; exact h ()
  | succ n ih =>
    have branch (b : Bool) (x : Cube n) :
        walsh n (fun t => f (b,t)) x = walsh n (fun t => g (b,t)) x := by
      have h0 := h (false, x)
      have h1 := h (true, x)
      simp only [walsh, Bool.false_eq_true, ↓reduceIte] at h0 h1
      cases b <;> omega
    intro ⟨b, d⟩
    exact ih _ _ (branch b) d

def spike : (n : Nat) → Int → Cube n → Int
  | 0, a, _ => a
  | n+1, a, (b,d) => if b then 0 else spike n a d

theorem walsh_zero (n) (x : Cube n) : walsh n (fun _ => 0) x = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨b, x⟩ := x
    cases b <;> simp [walsh, ih]

theorem walsh_spike (n) (a : Int) (x : Cube n) : walsh n (spike n a) x = a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨b,x⟩ := x
    cases b <;> simp [walsh, spike, ih, walsh_zero]

theorem spike_off (n) (a : Int) (d : Cube n) (hd : d ≠ origin n) :
    spike n a d = 0 := by
  induction n with
  | zero => cases d; exact (hd rfl).elim
  | succ n ih =>
    obtain ⟨b,d⟩ := d
    cases b
    · exact ih d (fun he => hd (congrArg (fun t => (false,t)) he))
    · rfl

theorem flat_correlation_zero (n) (f : Cube n → Int) (a : Int)
    (flat : ∀ x, walsh n f x * walsh n f x = a) (d : Cube n) (hd : d ≠ origin n) :
    corr n f f d = 0 := by
  have h := walsh_injective n (corr n f f) (spike n a)
    (fun x => (walsh_corr n f f x).trans ((flat x).trans (walsh_spike n a x).symm)) d
  exact h.trans (spike_off n a d hd)

def pairSum : (n : Nat) → (Cube n → Int) → Cube n → Int
  | 0, _, _ => 0
  | n+1, f, (true, d) => corr n (fun x => f (false,x)) (fun x => f (true,x)) d
  | n+1, f, (false, d) =>
    pairSum n (fun x => f (false,x)) d + pairSum n (fun x => f (true,x)) d

theorem corr_double (n) (f : Cube n → Int) (d : Cube n) (hd : d ≠ origin n) :
    corr n f f d = 2 * pairSum n f d := by
  induction n with
  | zero => cases d; exact (hd rfl).elim
  | succ n ih =>
    obtain ⟨b, d⟩ := d
    cases b
    · have hd' : d ≠ origin n := fun he => hd (congrArg (fun t => (false,t)) he)
      simp only [corr, pairSum, Bool.not_false]
      rw [ih _ _ hd', ih _ _ hd']; omega
    · simp only [corr, pairSum, Bool.not_true]
      rw [corr_symm n (fun x => f (true,x))]; omega

theorem corr_mod (n) (f g : Cube n → Int) (d : Cube n) :
    corr n (fun t => f t % 2) (fun t => g t % 2) d % 2 = corr n f g d % 2 := by
  induction n with
  | zero => exact (Int.mul_emod _ _ _).symm
  | succ n ih =>
    obtain ⟨b,d⟩ := d
    simp only [corr]
    rw [Int.add_emod, ih, ih, ← Int.add_emod]

theorem pairSum_mod (n) (f : Cube n → Int) (d : Cube n) :
    pairSum n (fun t => f t % 2) d % 2 = pairSum n f d % 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨b,d⟩ := d
    cases b
    · simp only [pairSum]
      rw [Int.add_emod, ih, ih, ← Int.add_emod]
    · exact corr_mod n _ _ d

/-- The residue function is the 0/1 indicator of the odd coefficients.
Its unordered pair sum therefore counts the pairs of odd positions. -/
theorem odd_pairs_even (n) (f : Cube n → Int) (a : Int)
    (flat : ∀ x, walsh n f x * walsh n f x = a) (d : Cube n) (hd : d ≠ origin n) :
    pairSum n (fun t => f t % 2) d % 2 = 0 := by
  have hc := flat_correlation_zero n f a flat d hd
  have hp := corr_double n f d hd
  rw [pairSum_mod]
  omega

end Walsh64
