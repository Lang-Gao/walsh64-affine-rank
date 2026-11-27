import Walsh64.Normalize
import Walsh64.FourPairs

namespace Walsh64

def mass (n) (f : Cube n → Int) := total n (fun t => max (f t) (-f t))

private theorem transform_bound (n) (f : Cube n → Int) (x : Cube n) :
    -mass n f ≤ walsh n f x ∧ walsh n f x ≤ mass n f := by
  induction n with
  | zero =>
    change -max (f ()) (-f ()) ≤ f () ∧ f () ≤ max (f ()) (-f ())
    have h := Int.le_max_left (f ()) (-f ())
    have k := Int.le_max_right (f ()) (-f ())
    omega
  | succ n ih =>
    obtain ⟨b,x⟩ := x
    have l := ih (fun t => f (false,t)) x
    have r := ih (fun t => f (true,t)) x
    cases b <;> simp only [mass,total,walsh,Bool.false_eq_true,↓reduceIte] at l r ⊢ <;> omega

theorem character_sign (n) (t y : Cube n) : character n t y = 1 ∨ character n t y = -1 := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    obtain ⟨a,t⟩ := t; obtain ⟨b,y⟩ := y
    rcases ih t y with h|h <;> cases a <;> cases b <;> simp [character,h]

theorem character_xor (n) (p x y : Cube n) :
    character n p (vxor n x y) = character n p x * character n p y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a,p⟩ := p; obtain ⟨b,x⟩ := x; obtain ⟨c,y⟩ := y
    cases a <;> cases b <;> cases c <;> simp [character, vxor, ih, Int.neg_mul, Int.mul_neg]

theorem modulate (n) (f : Cube n → Int) (x y : Cube n) :
    walsh n (fun t => f t * character n t y) x = walsh n f (vxor n x y) := by
  rw [walsh_expansion, walsh_expansion]; congr 2
  funext t
  rw [character_xor,Int.mul_assoc,Int.mul_comm (character n t y)]

def slice (n) (f : Cube n → Int) (y : Cube n) (k : Int) (t : Cube n) :=
  if character n t y = k then f t else 0

/-- Every nonempty affine hyperplane slice of an amplitude-eight flat
integer spectrum has absolute coefficient mass at least eight. -/
theorem small_slice_zero (n) (f : Cube n → Int)
    (flat : ∀ x, walsh n f x = 8 ∨ walsh n f x = -8)
    (y : Cube n) (k : Int) (sign : k = 1 ∨ k = -1)
    (small : mass n (slice n f y k) < 8) :
    ∀ t, slice n f y k t = 0 := by
  let p := slice n f y 1
  let q := slice n f y (-1)
  have hpq : (fun t => p t + q t) = f := by
    funext t; rcases character_sign n t y with h|h <;> simp [p,q,slice,h]
  have hpm : (fun t => p t - q t) = (fun t => f t * character n t y) := by
    funext t; rcases character_sign n t y with h|h <;> simp [p,q,slice,h]
  apply walsh_injective n _ (fun _ => 0)
  intro x
  have a := flat x
  have b := flat (vxor n x y)
  have l := walsh_add n p q x
  have r := walsh_sub n p q x
  rw [hpq] at l; rw [hpm,modulate] at r
  have hg := transform_bound n (slice n f y k) x
  rw [walsh_zero]
  rcases sign with h|h
  · subst k
    change walsh n p x = 0
    change -mass n p ≤ walsh n p x ∧ walsh n p x ≤ mass n p at hg
    change mass n p < 8 at small
    omega
  · subst k
    change walsh n q x = 0
    change -mass n q ≤ walsh n q x ∧ walsh n q x ≤ mass n q at hg
    change mass n q < 8 at small
    omega

theorem total_mono (n) (f g : Cube n → Int) (h : ∀ t, f t ≤ g t) :
    total n f ≤ total n g := by
  induction n with
  | zero => exact h ()
  | succ n ih => exact Int.add_le_add (ih _ _ (fun t => h (false,t))) (ih _ _ (fun t => h (true,t)))

private theorem twice_total (n) (f : Cube n → Int) :
    total n (fun t => 2 * f t) = 2 * total n f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total,ih,Int.mul_add]

/-- When there are at most two doubles, any character constant on the
singleton support is constant on the entire support. Applies to each
of the two 56-singleton branches of the first quotient. -/
theorem singleton_hyperplane (n) (f : Cube n → Int)
    (flat : ∀ x, walsh n f x = 8 ∨ walsh n f x = -8)
    (values : ∀ t, signedOrZero (f t) ∨ doubled (f t)) (few : countMag n 2 f ≤ 2)
    (y : Cube n) (c : Int) (hc : c = 1 ∨ c = -1)
    (singles : ∀ t, atMag 1 (f t) = 1 → character n t y = c) :
    ∀ t, f t ≠ 0 → character n t y = c := by
  have neg : -c = 1 ∨ -c = -1 := by omega
  have apart : c ≠ -c := by omega
  have bound (t) : max (slice n f y (-c) t) (-(slice n f y (-c) t)) ≤ 2 * atMag 2 (f t) := by
    rcases values t with (h|h|h)|(h|h)
    · simp [slice,h,atMag]
    · have hz := singles t (by simp [h,atMag])
      simp [slice,h,atMag,hz,apart]
    · have hz := singles t (by simp [h,atMag])
      simp [slice,h,atMag,hz,apart]
    · by_cases hs : character n t y = -c <;> simp [slice,h,atMag,hs] <;> decide
    · by_cases hs : character n t y = -c <;> simp [slice,h,atMag,hs] <;> decide
  have hb := total_mono n _ _ bound
  rw [twice_total] at hb
  have small : mass n (slice n f y (-c)) < 8 := by unfold mass; unfold countMag at few; omega
  have hz := small_slice_zero n f flat y (-c) neg small
  intro t ht
  by_cases he : character n t y = c
  · exact he
  · have ha := character_sign n t y
    have hneg : character n t y = -c := by omega
    exact (ht (by simpa [slice,hneg] using hz t)).elim

/-- First quotient in coordinates adapted to the four-pair direction.
The common 56-point singleton support fills the affine span of the quotient. -/
theorem first_singletons_span (n) (f : Cube (n+1) → Int) (hw : CubeWitness (n+1) f)
    (four : pairsAt n 1 f = 4) : FullAffine n (fun t => atMag 1 (fold n f false t)) := by
  obtain ⟨span,signed,_,flat⟩ := hw
  have counts b := first_fold n f signed flat b
  have size : countMag n 1 (fold n f false) = 56 := by have h := counts false; omega
  have shared (t) (b : Bool) : atMag 1 (fold n f b t) = atMag 1 (fold n f false t) := by
    rcases signed (false,t) with l|l|l <;> rcases signed (true,t) with r|r|r <;>
      cases b <;> simp [atMag,fold,l,r]
  have range' (b) (t) : signedOrZero (fold n f b t) ∨ doubled (fold n f b t) := by
    rcases signed (false,t) with l|l|l <;> rcases signed (true,t) with r|r|r <;>
      cases b <;> simp [fold,l,r,signedOrZero,doubled]
  intro y k constant
  have one : ∃ t, atMag 1 (fold n f false t) ≠ 0 := by
    apply Classical.byContradiction
    intro none
    have he : (fun t => atMag 1 (fold n f false t)) = (fun _ => 0) := by
      funext t; apply Classical.byContradiction; intro h; exact none ⟨t,h⟩
    unfold countMag at size; rw [he] at size
    have hz (m : Nat) : total m (fun _ => 0) = 0 := by
      induction m with | zero => rfl | succ m ih => simp [total,ih]
    rw [hz] at size; contradiction
  obtain ⟨t,h⟩ := one
  have hk := character_sign n t y
  rw [constant t h] at hk
  have branch (b) (t) (h : fold n f b t ≠ 0) : character n t y = k := by
    have hcnt := counts b
    apply singleton_hyperplane n (fold n f b)
      (fun x => signs_of_square _ (flat_fold n f 64 flat b x)) (range' b) (by omega) y k hk _ t h
    intro v hv
    rw [shared v b] at hv
    apply constant v
    change atMag 1 (fold n f false v) ≠ 0
    rw [hv]; decide
  have he : (false,y) = origin (n+1) := by
    apply span (false,y) k
    intro ⟨b,t⟩ h
    have hn : fold n f false t ≠ 0 ∨ fold n f true t ≠ 0 := by
      cases b <;> simp only [fold, Bool.false_eq_true, ↓reduceIte] <;> omega
    rcases hn with hl|hr
    · simpa [character] using branch false t hl
    · simpa [character] using branch true t hr
  exact congrArg Prod.snd he

end Walsh64
