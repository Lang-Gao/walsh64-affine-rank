import Walsh64.Terminal

namespace Walsh64

def cubeList : (n : Nat) → List (Cube n)
  | 0 => [()]
  | n+1 => (cubeList n).map (fun t => (false,t)) ++ (cubeList n).map (fun t => (true,t))

def character : (n : Nat) → Cube n → Cube n → Int
  | 0, _, _ => 1
  | n+1, (b,s), (u,x) => if b && u then -(character n s x) else character n s x

theorem sum_append (xs ys : List Int) : (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.sum_cons, ih, Int.add_assoc]

private theorem sum_negative (xs : List α) (f : α → Int) :
    (xs.map (fun x => -(f x))).sum = -(xs.map f).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.sum_cons, ih]; omega

theorem walsh_expansion (n) (f : Cube n → Int) (x : Cube n) :
    walsh n f x = ((cubeList n).map (fun t => f t * character n t x)).sum := by
  induction n with
  | zero => simp [walsh, cubeList, character]
  | succ n ih =>
    obtain ⟨u,x⟩ := x
    cases u <;> simp only [walsh, cubeList, List.map_append, List.map_map,
      Function.comp_def, character, Bool.false_and, Bool.true_and,
      Bool.false_eq_true, ↓reduceIte, sum_append, Int.mul_neg, sum_negative, ih] <;> omega

theorem perm_sum {l r : List Int} (perm : l.Perm r) : l.sum = r.sum := by
  induction perm with
  | nil => rfl
  | cons x _ ih => simp [List.sum_cons, ih]
  | swap => simp [List.sum_cons]; omega
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

/-- Fourier-coordinate data for an affine change p ↦ Lp+b. Reindexing
uses a permutation of the cube. Its character law uses the dual map and
a common sign from translation. No flatness assumption occurs here. -/
structure Coordinates (n : Nat) where
  position : Cube n → Cube n
  dual : Cube n → Cube n
  phase : Cube n → Int
  isSign : ∀ x, phase x = 1 ∨ phase x = -1
  perm : ((cubeList n).map position).Perm (cubeList n)
  law : ∀ t x, character n t x = phase x * character n (position t) (dual x)

theorem walsh_reindex (n) (c : Coordinates n) (f : Cube n → Int) (x : Cube n) :
    walsh n (fun t => f (c.position t)) x = c.phase x * walsh n f (c.dual x) := by
  rw [walsh_expansion, walsh_expansion]
  have hp := perm_sum (c.perm.map (fun t => f t * character n t (c.dual x)))
  simp only [List.map_map, Function.comp_def] at hp
  rcases c.isSign x with hs | hs
  · have hl (t) := c.law t x
    simp only [hs, Int.one_mul] at hl ⊢
    simpa only [hl] using hp
  · have hl (t) := c.law t x
    simp only [hs, Int.neg_mul, Int.one_mul] at hl ⊢
    simp only [hl, Int.mul_neg, sum_negative]
    omega

theorem Terminal.excludes_in_coordinates (m : Terminal.Model) (c : Coordinates 13)
    (f : Cube 13 → Int) (a : Int)
    (hodd : ∀ t, f (c.position t) % 2 = Terminal.support m t) :
    ¬ (∀ x, walsh 13 f x * walsh 13 f x = a) := by
  intro h
  apply Terminal.excludes m (fun t => f (c.position t)) hodd a
  intro x
  rw [walsh_reindex]
  rcases c.isSign x with hs | hs <;> simpa [hs, Int.neg_mul, Int.mul_neg] using h (c.dual x)

end Walsh64
