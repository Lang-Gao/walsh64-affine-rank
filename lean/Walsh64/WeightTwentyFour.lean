import Walsh64.CapTwentyFour

namespace Walsh64.WeightTwentyFour

open CapHigh

private theorem admissible {n} (g : Cube n → Int) (div : Divisible 16 g) (y : Cube n) (k : Int)
    (hk : k=1 ∨ k= -1) :
    let a := oddWeight (slice n g y k)
    (a=0 ∨ 8≤a) ∧ a%2=0 ∧ a≠10 := by
  have dv := slice_half 8 g div y k hk
  exact ⟨odd_weight_minimum 3 _ dv,even_weight _ 4 dv,no_ten _ _ dv⟩

private theorem odd_energy {n} (g : Cube n → Int) :
    energy n (fun t => g t%2) = oddWeight g := by
  rw [energy_sum]; apply congrArg (total n); funext t
  have a : g t%2=0 ∨ g t%2=1 := by omega
  rcases a with v|v <;> rw [v] <;> decide

private theorem energy_lower {n} (g : Cube n → Int) (v : Int)
    (h : ∀ y, v ≤ walsh n (fun t => g t%2) y * walsh n (fun t => g t%2) y) : v ≤ oddWeight g := by
  have le := total_mono n _ _ h
  have unit : total n (fun _ => v) = v*(2:Int)^n := by
    have z := total_mul n v (fun _ => 1)
    simpa only [Int.mul_one,total_one] using z
  rw [unit,sum_squares,odd_energy,Int.mul_comm v] at le
  have pos : 0 < (2:Int)^n := Int.pow_pos (by decide)
  exact Int.le_of_mul_le_mul_left le pos

/-- An 18-point odd support has no nonconstant cut: the only possible
positive split would be 8+10, but weight ten is impossible. -/
theorem no_eighteen (n) (g : Cube n → Int) (div : Divisible 16 g) : oddWeight g ≠ 18 := by
  intro w
  have big : 324 ≤ oddWeight g := by
    apply energy_lower
    intro y
    have a := admissible g div y 1 (Or.inl rfl)
    have b := admissible g div y (-1) (Or.inr rfl)
    dsimp only at a b
    have sum := split_weight g y
    have v := bias g y
    have vals : walsh n (fun t => g t%2) y = 18 ∨ walsh n (fun t => g t%2) y = -18 := by omega
    rcases vals with h|h <;> rw [h] <;> decide
  omega

/-- At weight 22 every nonconstant cut would split 8+14. Its unsigned
Walsh value would then have magnitude six, already too large in mean square. -/
theorem no_twenty_two (n) (g : Cube n → Int) (div : Divisible 16 g) : oddWeight g ≠ 22 := by
  intro w
  have big : 36 ≤ oddWeight g := by
    apply energy_lower
    intro y
    have a := admissible g div y 1 (Or.inl rfl)
    have b := admissible g div y (-1) (Or.inr rfl)
    dsimp only at a b
    have sum := split_weight g y
    have v := bias g y
    have vals : walsh n (fun t => g t%2) y = 22 ∨ walsh n (fun t => g t%2) y = -22 ∨
        walsh n (fun t => g t%2) y = 6 ∨ walsh n (fun t => g t%2) y = -6 := by omega
    rcases vals with h|h|h|h <;> rw [h] <;> decide
  omega

/-- A 26-set would have cuts 8+18 or 12+14 besides the two constant
cuts. The square of every unsigned Walsh coefficient would be 1 modulo
three, contradicting mean square 26. -/
theorem no_twenty_six (n) (g : Cube n → Int) (div : Divisible 16 g) : oddWeight g ≠ 26 := by
  intro wt
  let s := fun t => g t%2
  have one (y) : (walsh n s y * walsh n s y)%3 = (1:Int)%3 := by
    have a := admissible g div y 1 (Or.inl rfl)
    have b := admissible g div y (-1) (Or.inr rfl)
    dsimp only at a b
    have sum := split_weight g y
    have v := bias g y; change walsh n s y = _ at v
    have vals : walsh n s y = 26 ∨ walsh n s y = -26 ∨ walsh n s y = 10 ∨ walsh n s y = -10 ∨
        walsh n s y = 2 ∨ walsh n s y = -2 := by omega
    rcases vals with h|h|h|h|h|h <;> rw [h] <;> decide
  have z := total_mod n 3 (fun y => walsh n s y * walsh n s y) (fun _ => 1) one
  rw [sum_squares,odd_energy,wt,total_one] at z
  have p := pow_two_mod_three n
  omega

/-- Every nonconstant affine cut of a 24-set is 8+16, 12+12, or 16+8. -/
theorem cut_weights {n} (g : Cube n → Int) (div : Divisible 16 g) (wt : oddWeight g = 24)
    (y : Cube n) (k : Int) (hk : k=1 ∨ k= -1) :
    let w := oddWeight (slice n g y k)
    w=0 ∨ w=8 ∨ w=12 ∨ w=16 ∨ w=24 := by
  have a := admissible g div y 1 (Or.inl rfl)
  have b := admissible g div y (-1) (Or.inr rfl)
  dsimp only at a b ⊢
  have sum := split_weight g y
  rcases hk with rfl|rfl <;> omega

/-- A 24-point odd support has an affine cut of weight eight. If every
nontrivial cut balanced, all squared Walsh values would vanish modulo
nine, contrary to Parseval for an indicator of size twenty-four. -/
theorem eight_cut {n} (g : Cube n → Int) (div : Divisible 16 g) (wt : oddWeight g=24) :
    ∃ (y : Cube n) (k : Int), (k=1 ∨ k= -1) ∧ oddWeight (slice n g y k) = 8 := by
  apply Classical.byContradiction; intro no
  have small (y) (k) (hk : k=1 ∨ k= -1) : oddWeight (slice n g y k) ≠ 8 :=
    fun h => no ⟨y,k,hk,h⟩
  let s := fun t => g t%2
  have nine (y) : (walsh n s y * walsh n s y)%9 = (0:Int)%9 := by
    have a := cut_weights g div wt y 1 (Or.inl rfl)
    have b := cut_weights g div wt y (-1) (Or.inr rfl)
    have l := small y 1 (Or.inl rfl)
    have r := small y (-1) (Or.inr rfl)
    dsimp only at a b
    have sum := split_weight g y
    have bi := bias g y; change walsh n s y = _ at bi
    have vals : walsh n s y = 24 ∨ walsh n s y = 0 ∨ walsh n s y = -24 := by omega
    rcases vals with v|v|v <;> rw [v] <;> decide
  have z := total_mod n 9 (fun y => walsh n s y * walsh n s y) (fun _ => 0) nine
  rw [sum_squares,odd_energy,wt,total_zero] at z
  have p := pow_two_mod_three n
  omega

/-- Choose an eight-point affine three-flat and its sixteen-point
complementary section inside the 24-point support. -/
theorem eight_flat_cut {n} (g : Cube n → Int) (div : Divisible 16 g) (wt : oddWeight g=24) :
    ∃ (y : Cube n) (k : Int), (k=1 ∨ k= -1) ∧ oddWeight (slice n g y k) = 8 ∧
      oddWeight (slice n g y (-k)) = 16 ∧ CapTwentyFour.AffineFlat (slice n g y k) 3 := by
  obtain ⟨y,k,hk,small⟩ := eight_cut g div wt
  refine ⟨y,k,hk,small,?_,CapTwentyFour.minimum_flat 3 _ (slice_half 8 g div y k hk) small⟩
  have split := split_weight g y
  rcases hk with rfl|rfl <;> (try simp only [Int.neg_neg]) <;> omega

end Walsh64.WeightTwentyFour
