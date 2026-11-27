import Walsh64.WeightTwentyFour

namespace Walsh64.CosetOccupancy

open CapHigh

private theorem transform_shift (n) (f : Cube n → Int) (p x : Cube n) :
    walsh n (fun t => f (vxor n p t)) x = character n p x * walsh n f x := by
  induction n with
  | zero => simp [walsh,character,vxor]
  | succ n ih =>
    obtain ⟨b,p⟩ := p; obtain ⟨a,x⟩ := x
    have l := ih (fun t => f (false,t)) p x
    have r := ih (fun t => f (true,t)) p x
    try dsimp only at l r
    cases a <;> cases b <;> simp [walsh,vxor,character,l,r,Int.mul_add,Int.mul_sub,Int.neg_mul] <;> omega

private theorem total_shift (n) (f : Cube n → Int) (p : Cube n) :
    total n (fun t => f (vxor n p t)) = total n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨b,p⟩ := p
    have l := ih (fun t => f (false,t)) p
    have r := ih (fun t => f (true,t)) p
    cases b <;> simp [total,vxor,Int.add_comm] <;> omega

private theorem parity_intersection (a b : Int) :
    0 ≤ (a%2)*(b%2) ∧ (a%2)*(b%2) ≤ a%2 ∧
      (a+b)%2 + 2*((a%2)*(b%2)) = a%2 + b%2 := by
  have x : a%2=0 ∨ a%2=1 := by omega
  have y : b%2=0 ∨ b%2=1 := by omega
  rw [Int.add_emod]
  rcases x with h|h <;> rcases y with k|k <;> rw [h,k] <;> decide

/-- Translating the smaller of two sections changes its Fourier signs.
Every coefficient of their new sum remains divisible by sixteen when
both transforms of the original sum and difference were so divisible. -/
theorem translated_overlap_data {n} (a b : Cube n → Int)
    (small : oddWeight a = 8)
    (plus : ∀ y, (walsh n a y + walsh n b y)%16 = 0)
    (minus : ∀ y, (walsh n a y - walsh n b y)%16 = 0) (p : Cube n) :
    let j := total n (fun t => (a (vxor n p t)%2)*(b t%2))
    ∃ s : Cube n → Int, Divisible 16 s ∧ 0 ≤ j ∧ j ≤ 8 ∧ oddWeight s = 8 + oddWeight b - 2*j := by
  let c := fun t => a (vxor n p t)
  let j := fun t => (c t%2)*(b t%2)
  let s := fun t => c t+b t
  have div : Divisible 16 s := by
    intro y; change walsh n (fun t => a (vxor n p t) + b t) y %16 = 0
    rw [walsh_add,transform_shift]
    rcases character_sign n p y with h|h
    · simpa [h] using plus y
    · rw [h,Int.neg_one_mul]; have z := minus y; omega
  have shifted : oddWeight c = 8 := (total_shift n (fun t => a t%2) p).trans small
  have lower : 0 ≤ total n j := by
    rw [← total_zero n]; exact total_mono n _ _ (fun t => (parity_intersection (c t) (b t)).1)
  have upper : total n j ≤ oddWeight c :=
    total_mono n _ _ (fun t => (parity_intersection (c t) (b t)).2.1)
  have sum : oddWeight s + 2*total n j = oddWeight c + oddWeight b := by
    unfold oddWeight; rw [←total_mul,←total_add,←total_add]; apply congrArg (total n)
    funext t; exact (parity_intersection (c t) (b t)).2.2
  change ∃ u : Cube n → Int, Divisible 16 u ∧ 0 ≤ total n j ∧ total n j ≤ 8 ∧ oddWeight u = 8 + oddWeight b - 2*total n j
  exact ⟨s,div,lower,by omega,by omega⟩

private theorem translated_overlap {n} (a b : Cube n → Int)
    (small : oddWeight a = 8) (big : oddWeight b = 16)
    (plus : ∀ y, (walsh n a y + walsh n b y)%16 = 0)
    (minus : ∀ y, (walsh n a y - walsh n b y)%16 = 0) (p : Cube n) :
    let j := total n (fun t => (a (vxor n p t)%2)*(b t%2))
    j = 0 ∨ j = 4 := by
  let j := total n (fun t => (a (vxor n p t)%2)*(b t%2))
  obtain ⟨s,div,lo,hi,eq⟩ := translated_overlap_data a b small plus minus p
  change oddWeight s = 8 + oddWeight b - 2*j at eq
  change j=0 ∨ j=4
  have min := odd_weight_minimum 4 s div
  change oddWeight s = 0 ∨ 16 ≤ oddWeight s at min
  have no18 := WeightTwentyFour.no_eighteen _ s div
  have no20 := no_twenty _ s div
  have no22 := WeightTwentyFour.no_twenty_two _ s div
  omega

/-- In an 8+16 hyperplane split, every translate of the eight-point
odd support intersects the sixteen-point side in zero or four points. -/
theorem opposite_intersection {n} (g : Cube n → Int) (div : Divisible 16 g) (u : Cube n)
    (k : Int) (hk : k=1 ∨ k= -1) (small : oddWeight (slice n g u k) = 8)
    (big : oddWeight (slice n g u (-k)) = 16) (p : Cube n) :
    let j := total n (fun t => (slice n g u k (vxor n p t)%2) * (slice n g u (-k) t%2))
    j=0 ∨ j=4 := by
  apply translated_overlap _ _ small big
  · intro y; have h := (split_transform n g u y).1; have z := div y
    rcases hk with rfl|rfl <;> (try simp only [Int.neg_neg]) <;> omega
  · intro y; have h := (split_transform n g u y).2; have z := div (vxor n y u)
    rcases hk with rfl|rfl <;> (try simp only [Int.neg_neg]) <;> omega

/-- Coordinate form of the translated-intersection rule. -/
theorem translated_intersection {n} (g : Cube (n+1) → Int) (div : Divisible 16 g)
    (small : oddWeight (fun t => g (false,t)) = 8) (big : oddWeight (fun t => g (true,t)) = 16)
    (p : Cube n) :
    let j := total n (fun t => (g (false,vxor n p t)%2)*(g (true,t)%2))
    j=0 ∨ j=4 := by
  apply translated_overlap _ _ small big
  · exact fun y => div (false,y)
  · exact fun y => div (true,y)

end Walsh64.CosetOccupancy