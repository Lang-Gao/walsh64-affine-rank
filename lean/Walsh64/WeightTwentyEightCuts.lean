import Walsh64.WeightTwentyFourEndpoint

namespace Walsh64.WeightTwentyEight
open CapHigh PlaneRank

theorem cut_options {n} (g : Cube n → Int) (div : Divisible 16 g)
    (wt : oddWeight g = 28) (y : Cube n) (k : Int) (hk : k = 1 ∨ k = -1) :
    let c := oddWeight (slice n g y k)
    c=0 ∨ c=8 ∨ c=12 ∨ c=14 ∨ c=16 ∨ c=20 ∨ c=28 := by
  have split := split_weight g y
  have p := slice_half 8 g div y 1 (Or.inl rfl)
  have q := slice_half 8 g div y (-1) (Or.inr rfl)
  have m := odd_weight_minimum 3 _ p
  have n := odd_weight_minimum 3 _ q
  change _ = 0 ∨ 8 ≤ _ at m n
  have ep := even_weight _ 4 p
  have eq := even_weight _ 4 q
  have tp := no_ten _ _ p
  have tq := no_ten _ _ q
  dsimp only
  rcases hk with rfl|rfl <;> omega

theorem overlap_count {n} (g : Cube n → Int) (div : Divisible 16 g) (j : Int)
    (nonneg : 0 ≤ j) (limit : j ≤ 8) (weight : oddWeight g = 28-2*j) :
    j=0 ∨ j=2 ∨ j=6 := by
  have lower := odd_weight_minimum 4 _ div
  change _ = 0 ∨ 16 ≤ _ at lower
  have w18 := WeightTwentyFour.no_eighteen n g div
  have w20 := CapHigh.no_twenty n g div
  have w22 := WeightTwentyFour.no_twenty_two n g div
  have w26 := WeightTwentyFour.no_twenty_six n g div
  omega

/-- Translating the eight-point side gives intersection sizes zero, two or six. -/
theorem opposite_intersection {n} (g : Cube n → Int) (div : Divisible 16 g) (u : Cube n)
    (k : Int) (hk : k=1 ∨ k= -1) (small : oddWeight (slice n g u k) = 8)
    (big : oddWeight (slice n g u (-k)) = 20) (p : Cube n) :
    let j := total n (fun t => (slice n g u k (vxor n p t)%2) * (slice n g u (-k) t%2))
    j=0 ∨ j=2 ∨ j=6 := by
  have plus (y) : (walsh n (slice n g u k) y + walsh n (slice n g u (-k)) y)%16=0 := by
    have h := (split_transform n g u y).1; have z := div y
    rcases hk with rfl|rfl <;> (try simp only [Int.neg_neg]) <;> omega
  have minus (y) : (walsh n (slice n g u k) y - walsh n (slice n g u (-k)) y)%16=0 := by
    have h := (split_transform n g u y).2; have z := div (vxor n y u)
    rcases hk with rfl|rfl <;> (try simp only [Int.neg_neg]) <;> omega
  obtain ⟨f,hf,lo,hi,eq⟩ := CosetOccupancy.translated_overlap_data _ _ small plus minus p
  rw [big] at eq
  exact overlap_count f hf _ lo hi eq

end Walsh64.WeightTwentyEight