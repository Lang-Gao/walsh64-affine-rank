import Walsh64.SecondQuotient

namespace Walsh64

/-- Degree of the square-free mask restricted to its first n bits. -/
def maskDegree : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, m => (if m.testBit 0 then 1 else 0) + maskDegree n (m/2)

private theorem mask_step (n) (m : Nat) (g : Cube (n+1) → Int) :
    total (n+1) (fun t => g t * monomial (n+1) m t) =
      if m.testBit 0 then total n (fun t => g (true,t) * monomial n (m/2) t)
      else total n (fun t => fold n g false t * monomial n (m/2) t) := by
  cases h : m.testBit 0 <;>
    simp only [total,monomial,h,Bool.false_and,Bool.true_and,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,↓reduceIte,Int.mul_zero,total_zero,Int.zero_add,fold,Int.add_mul,total_add]

/-- Successive restriction to selected high bits divides the guaranteed
power of two by two. Folding an unselected bit costs no divisibility. -/
theorem restricted_divisibility (n m h) (g : Cube n → Int)
    (fits : maskDegree n m ≤ h)
    (divides : ∀ x, walsh n g x % ((2:Int)^h) = 0) :
    total n (fun t => g t * monomial n m t) % ((2:Int)^(h-maskDegree n m)) = 0 := by
  induction n generalizing m h with
  | zero => simpa [total,monomial,maskDegree,walsh] using divides ()
  | succ n ih =>
    rw [mask_step]; cases hb : m.testBit 0
    · simp only [maskDegree,hb,Bool.false_eq_true,↓reduceIte,Nat.zero_add] at fits ⊢
      exact ih (m/2) h (fold n g false) fits (fun x => by rw [walsh_fold]; exact divides _)
    · simp only [maskDegree,hb,↓reduceIte] at fits ⊢
      cases h with
      | zero => omega
      | succ h =>
        have d (x : Cube n) : walsh n (fun t => g (true,t)) x % ((2:Int)^h) = 0 := by
          have p := divides (false,x); have q := divides (true,x)
          simp only [walsh,Bool.false_eq_true,↓reduceIte,Int.pow_succ] at p q
          let r := (2:Int)^h
          let z := walsh n (fun t => g (true,t)) x
          let u := walsh n (fun t => g (false,t)) x
          obtain ⟨j,hj⟩ := Int.dvd_of_emod_eq_zero p
          obtain ⟨k,hk⟩ := Int.dvd_of_emod_eq_zero q
          apply Int.emod_eq_zero_of_dvd
          refine ⟨j-k,?_⟩
          change u+z = r*2*j at hj; change u-z = r*2*k at hk
          change z = r*(j-k)
          rw [Int.mul_sub]
          have hTwo (s : Int) : r*2*s = 2*(r*s) := by
            rw [Int.mul_comm r 2, Int.mul_assoc]
          rw [hTwo] at hj hk; omega
        rw [show h+1 - (1+maskDegree n (m/2)) = h-maskDegree n (m/2) by omega]
        exact ih _ _ _ (by omega) d

theorem sum_parity (n) (g j : Cube n → Int) (h : ∀ t, g t % 2 = j t % 2) :
    total n g % 2 = total n j % 2 := by
  induction n with
  | zero => exact h ()
  | succ n ih =>
    have l := ih _ _ (fun t => h (false,t))
    have r := ih _ _ (fun t => h (true,t))
    simp only [total]; omega

set_option maxRecDepth 16384 in
theorem flat_odd_moments13 (g : Cube 13 → Int) (flat : Flat64 13 g) (m : Nat)
    (hm : m ∈ Terminal.monomials 13 3) :
    total 13 (fun t => (g t % 2) * monomial 13 m t) % 2 = 0 := by
  have masks : (Terminal.monomials 13 3).all (fun s => maskDegree 13 s ≤ 3) = true := by decide
  have hd : maskDegree 13 m ≤ 3 := by simpa using List.all_eq_true.mp masks m hm
  -- Subtracting an even origin spike changes every Walsh value by eight.
  let z := fun t => g t - spike 13 8 t
  have dz (x : Cube 13) : walsh 13 z x % 16 = 0 := by
    change walsh 13 (fun t => g t - spike 13 8 t) x % 16 = 0
    rw [walsh_sub,walsh_spike]
    rcases signs_of_square _ (flat x) with hk|hk <;> rw [hk] <;> decide
  have hz := restricted_divisibility 13 m 4 z (by omega) dz
  have h0 : total 13 (fun t => z t * monomial 13 m t) % 2 = 0 := by
    have cases' : maskDegree 13 m = 0 ∨ maskDegree 13 m = 1 ∨
        maskDegree 13 m = 2 ∨ maskDegree 13 m = 3 := by omega
    rcases cases' with h|h|h|h <;> rw [h] at hz <;> omega
  rw [← h0]; apply sum_parity; intro t
  have ev : spike 13 8 t % 2 = 0 := by
    by_cases eq : t = origin 13
    · rw [eq,spike_origin]; decide
    · rw [spike_off _ _ _ eq]; decide
  have zz : z t % 2 = g t % 2 := by dsimp [z]; omega
  rw [Int.mul_emod (g t % 2),Int.mul_emod (z t),zz,Int.emod_emod]

end Walsh64
