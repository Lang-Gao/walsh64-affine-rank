import Walsh64.SparseSlices

/-! High direction multiplicities, from Walsh divisibility of the odd support.
All intermediary arrays may have arbitrary integer coefficients. -/
namespace Walsh64.CapHigh

def oddWeight {n} (g : Cube n → Int) : Int := total n (fun t => g t % 2)
def Divisible {n} (m : Int) (g : Cube n → Int) : Prop := ∀ x, walsh n g x % m = 0

private theorem origin_sum (n) (g : Cube n → Int) : walsh n g (origin n) = total n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp [walsh,origin,total,ih]

private theorem odd_nonneg {n} (g : Cube n → Int) : 0 ≤ oddWeight g := by
  rw [← total_zero n]; apply total_mono; intro t; omega

private theorem odd_at {n} (g : Cube n → Int) (v) (hv : g v % 2 = 1) : 1 ≤ oddWeight g := by
  rw [← indicator_total v]; apply total_mono; intro t
  by_cases h : t = v
  · subst t; simp [indicatorAt,hv]
  · simp [indicatorAt,h]; omega

private theorem two_points {n} (g : Cube n → Int) (h : 1 < oddWeight g) :
    ∃ p q : Cube n, p ≠ q ∧ g p % 2 = 1 ∧ g q % 2 = 1 := by
  have one : ∃ p, g p % 2 = 1 := by
    apply Classical.byContradiction; intro no
    have eq : (fun t => g t % 2) = (fun _ => 0) := by
      funext t; have hp : g t % 2 ≠ 1 := fun z => no ⟨t,z⟩; omega
    unfold oddWeight at h; rw [eq,total_zero] at h; omega
  obtain ⟨p,hp⟩ := one
  apply Classical.byContradiction; intro no
  have small : oddWeight g ≤ total n (indicatorAt p) := by
    apply total_mono; intro t
    by_cases e : t = p
    · subst t; simp [indicatorAt,hp]
    · have ht : g t % 2 ≠ 1 := fun z => no ⟨p,t,Ne.symm e,hp,z⟩
      simp [indicatorAt,e]; omega
  rw [indicator_total] at small; omega

theorem slice_half {n} (m : Int) (g : Cube n → Int) (h : Divisible (2*m) g)
    (y k) (hk : k=1 ∨ k= -1) : Divisible m (slice n g y k) := by
  intro x
  have split := split_transform n g y x
  dsimp only at split
  obtain ⟨u,hu⟩ := Int.dvd_of_emod_eq_zero (h x)
  obtain ⟨v,hv⟩ := Int.dvd_of_emod_eq_zero (h (vxor n x y))
  rw [Int.mul_assoc] at hu hv
  apply Int.emod_eq_zero_of_dvd
  rcases hk with rfl|rfl
  · refine ⟨u+v,?_⟩; rw [Int.mul_add]; omega
  · refine ⟨u-v,?_⟩; rw [Int.mul_sub]; omega

theorem even_weight {n} (g : Cube n → Int) (m : Int) (h : Divisible (2*m) g) :
    oddWeight g % 2 = 0 := by
  have same := sum_parity n (fun t => g t % 2) g (fun t => Int.emod_emod ..)
  obtain ⟨j,hj⟩ := Int.dvd_of_emod_eq_zero (h (origin n))
  rw [origin_sum,Int.mul_assoc] at hj
  unfold oddWeight; omega

theorem split_weight {n} (g : Cube n → Int) (y) :
    oddWeight (slice n g y 1) + oddWeight (slice n g y (-1)) = oddWeight g := by
  unfold oddWeight; rw [← total_add]; apply congrArg (total n); funext t
  rcases character_sign n t y with h|h <;> simp [slice,h]

private theorem odd_step {n} (m bound : Int)
    (prev : ∀ g : Cube n → Int, Divisible m g → oddWeight g = 0 ∨ bound ≤ oddWeight g)
    (g : Cube n → Int) (h : Divisible (2*m) g) : oddWeight g = 0 ∨ 2*bound ≤ oddWeight g := by
  by_cases z : oddWeight g = 0
  · exact Or.inl z
  · right
    have ev := even_weight g m h; have nonneg := odd_nonneg g
    obtain ⟨p,q,diff,hp,hq⟩ := two_points g (by omega)
    obtain ⟨y,hy⟩ := separates n p q diff
    have pos (t : Cube n) (k : Int) (ht : g t % 2 = 1) (hc : character n t y = k)
        (hk : k=1 ∨ k= -1) : bound ≤ oddWeight (slice n g y k) := by
      have h' := odd_at (slice n g y k) t (by simpa [slice,hc] using ht)
      rcases prev _ (slice_half m g h y k hk) with a|a <;> omega
    have pp := pos p _ hp rfl (character_sign n p y)
    have qq := pos q _ hq rfl (character_sign n q y)
    have sum := split_weight g y
    rcases character_sign n p y with a|a <;> rcases character_sign n q y with b|b <;>
      rw [a,b] at hy <;> simp only [a,b] at pp qq <;> omega

theorem odd_weight_minimum {n} (h : Nat) (g : Cube n → Int)
    (div : Divisible ((2:Int)^h) g) : oddWeight g = 0 ∨ (2:Int)^h ≤ oddWeight g := by
  induction h generalizing g with
  | zero => have nn := odd_nonneg g; simp only [Int.pow_zero]; omega
  | succ h ih =>
    rw [Int.pow_succ,Int.mul_comm] at div ⊢
    exact odd_step _ _ (fun v d => ih v d) g div

private theorem total_sub' (n) (f g : Cube n → Int) :
    total n (fun t => f t-g t) = total n f - total n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total,ih]; omega

theorem bias {n} (g : Cube n → Int) (y) :
    walsh n (fun t => g t % 2) y = oddWeight (slice n g y 1)-oddWeight (slice n g y (-1)) := by
  rw [walsh_expansion,← total_list]; unfold oddWeight; rw [← total_sub']
  apply congrArg (total n); funext t
  rcases character_sign n t y with h|h <;> simp [slice,h]

private theorem two_odd_in_frame {n} (g : Cube (n+1) → Int) (size : 1 < oddWeight g) :
    ∃ (d : Cube (n+1)) (c : Axis n d) (w : Cube n),
      g (c.pos (false,w)) % 2 = 1 ∧ g (c.pos (true,w)) % 2 = 1 := by
  obtain ⟨p,q,pq,hp,hq⟩ := two_points g size
  let d := vxor (n+1) p q
  let c := chooseAxis n d (fun h => pq ((xor_origin_iff _ p q).mp h))
  obtain ⟨⟨b,w⟩,_,he⟩ := List.mem_map.mp (c.perm.symm.mem_iff.mp (cube_mem _ p))
  have hq' : c.pos (!b,w) = q := by
    have h := c.axis w
    change vxor _ _ _ = vxor _ p q at h
    cases b
    · rw [he] at h
      have v := congrArg (vxor _ p) h
      simpa only [xor_twice] using v
    · rw [he] at h
      have v := congrArg (vxor _ p) h
      simpa only [xor_sandwich,xor_twice] using v
  refine ⟨d,c,w,?_⟩
  cases b <;> simp_all

/-- A support of size ten is impossible at Walsh divisibility eight.
Choose a paired direction. On the negative dual half its unsigned indicator
has Walsh values ±2, forcing four odd positions after folding despite
divisibility eight on the folded integer spectrum. -/
theorem no_ten (n) (g : Cube n → Int) (div : Divisible 8 g) : oddWeight g ≠ 10 := by
  intro ten
  cases n with
  | zero => change g () % 2 = 10 at ten; omega
  | succ n =>
    obtain ⟨d,c,w,h₀,h₁⟩ := two_odd_in_frame g (by omega)
    let v := fun t => g (c.pos t)
    let s := fun t => v t % 2
    have wt : oddWeight v = 10 := (frame_total c (fun t => g t % 2)).trans ten
    have dv : Divisible 8 v := fun x => by
      change walsh _ (fun t => g (c.pos t)) x % 8 = 0; rw [frame_walsh]; exact div _
    have lower (x : Cube n) (k : Int) (hk : k=1 ∨ k= -1) :
        4 ≤ oddWeight (slice (n+1) v (true,x) k) := by
      have sig := character_sign n w x
      have atPoint : 1 ≤ oddWeight (slice (n+1) v (true,x) k) := by
        rcases hk with rfl|rfl <;> rcases sig with h|h
        · exact odd_at _ (false,w) (by simpa [v,slice,character,h] using h₀)
        · exact odd_at _ (true,w) (by simpa [v,slice,character,h] using h₁)
        · exact odd_at _ (true,w) (by simpa [v,slice,character,h] using h₁)
        · exact odd_at _ (false,w) (by simpa [v,slice,character,h] using h₀)
      have min := odd_weight_minimum 2 _ (slice_half 4 v dv (true,x) k hk)
      change _ = 0 ∨ 4 ≤ _ at min; omega
    have flat (x) : walsh n (fold n s true) x * walsh n (fold n s true) x = 4 := by
      have plus := lower x 1 (Or.inl rfl); have minus := lower x (-1) (Or.inr rfl)
      have even := even_weight _ 2 (slice_half 4 v dv (true,x) 1 (Or.inl rfl))
      have sum := split_weight v (true,x)
      have bi := bias v (true,x)
      rw [walsh_fold]
      have pm : walsh (n+1) s (true,x) = 2 ∨ walsh (n+1) s (true,x) = -2 := by
        change walsh (n+1) s (true,x) = _ at bi; omega
      rcases pm with h|h <;> rw [h] <;> decide
    have energy4 := flat_energy n (fold n s true) 4 flat
    have eq : energy n (fold n s true) = oddWeight (fold n v true) := by
      rw [energy_sum]; apply congrArg (total n); funext t
      simp only [s,fold,↓reduceIte]
      by_cases p : v (false,t)%2 = 0 <;> by_cases q : v (true,t)%2 = 0
      all_goals have pl : v (false,t)%2 = 0 ∨ v (false,t)%2 = 1 := by omega
      all_goals have ql : v (true,t)%2 = 0 ∨ v (true,t)%2 = 1 := by omega
      all_goals rcases pl with hp|hp <;> rcases ql with hq|hq <;> rw [hp,hq] <;> omega
    have df : Divisible 8 (fold n v true) := fun x => by rw [walsh_fold]; exact dv _
    have min := odd_weight_minimum 3 _ df
    change oddWeight (fold n v true) = 0 ∨ 8 ≤ _ at min; omega

theorem sum_squares (n) (f : Cube n → Int) :
    total n (fun x => walsh n f x * walsh n f x) = (2:Int)^n * energy n f := by
  induction n with
  | zero => simp [walsh,total,energy]
  | succ n ih =>
    let l := fun t => f (false,t)
    let r := fun t => f (true,t)
    have pair (x) : (walsh (n+1) f (false,x)) * walsh (n+1) f (false,x) +
        (walsh (n+1) f (true,x)) * walsh (n+1) f (true,x) =
        2 * (walsh n l x * walsh n l x + walsh n r x * walsh n r x) := by
      simp only [walsh,l,r,Bool.false_eq_true,↓reduceIte,Int.add_mul,Int.mul_add,Int.mul_sub,Int.sub_mul]
      omega
    change total n _ + total n _ = _
    rw [← total_add,show (fun x => walsh (n+1) f (false,x) * walsh (n+1) f (false,x) +
      walsh (n+1) f (true,x) * walsh (n+1) f (true,x)) = _ from funext pair]
    rw [total_mul,total_add,ih,ih,← Int.mul_add,Int.pow_succ]
    change 2*((2:Int)^n * _) = ((2:Int)^n*2)*_
    rw [Int.mul_comm ((2:Int)^n) 2,Int.mul_assoc]; rfl

theorem total_mod (n) (m : Int) (f g : Cube n → Int) (h : ∀ t, f t % m = g t % m) :
    total n f % m = total n g % m := by
  induction n with
  | zero => exact h ()
  | succ n ih =>
    let fl := fun t => f (false,t); let fr := fun t => f (true,t)
    let gl := fun t => g (false,t); let gr := fun t => g (true,t)
    change (total n fl + total n fr)%m = (total n gl + total n gr)%m
    rw [Int.add_emod,ih fl gl (fun t => h (false,t)),ih fr gr (fun t => h (true,t)),← Int.add_emod]

theorem total_one (n) : total n (fun _ => 1) = (2:Int)^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [total,ih,Int.pow_succ]; omega

theorem pow_two_mod_three (n) : (2:Int)^n % 3 = 1 ∨ (2:Int)^n % 3 = 2 := by
  induction n with
  | zero => decide
  | succ n ih => rw [Int.pow_succ,Int.mul_emod]; rcases ih with h|h <;> rw [h] <;> decide

/-- For weight twenty each proper hyperplane split would be 8+12. The
squared Walsh transform of the unsigned support is then 1 modulo 3
at every character, contradicting Parseval since 20 is 2 modulo 3. -/
theorem no_twenty (n) (g : Cube n → Int) (div : Divisible 16 g) : oddWeight g ≠ 20 := by
  intro wt
  let s := fun t => g t % 2
  have ps : energy n s = 20 := by
    rw [energy_sum,← wt]; apply congrArg (total n); funext t
    by_cases h : s t = 0
    · change s t * s t = s t; rw [h]; decide
    · change s t * s t = s t
      have one : s t = 1 := by dsimp [s] at h ⊢; omega
      rw [one]; decide
  have vals (y) : (walsh n s y * walsh n s y)%3 = 1 := by
    have sides (k) (hk : k=1 ∨ k= -1) := slice_half 8 g div y k hk
    have p := sides 1 (Or.inl rfl); have q := sides (-1) (Or.inr rfl)
    have lc := odd_weight_minimum 3 _ p; have rc := odd_weight_minimum 3 _ q
    change _ = 0 ∨ 8 ≤ _ at lc rc
    have lt := no_ten _ _ p; have rt := no_ten _ _ q
    have le := even_weight _ 4 p; have re := even_weight _ 4 q
    have sum := split_weight g y; have bi := bias g y; change walsh n s y = _ at bi
    have vals : walsh n s y = -20 ∨ walsh n s y = -4 ∨ walsh n s y = 4 ∨ walsh n s y = 20 := by omega
    rcases vals with h|h|h|h <;> rw [h] <;> decide
  have congr := total_mod n 3 (fun x => walsh n s x * walsh n s x) (fun _ => 1) vals
  rw [sum_squares,ps,total_one,Int.mul_emod] at congr
  rcases pow_two_mod_three n with h|h <;> rw [h] at congr <;> contradiction

/-- The first quotient has 16-divisible Walsh transform after an even
origin spike is subtracted; this leaves its odd indicator unchanged. -/
private theorem odd_flat_bounds {n} (g : Cube n → Int) (flat : Flat64 n g) :
    (oddWeight g = 0 ∨ 16 ≤ oddWeight g) ∧ oddWeight g ≠ 20 := by
  let z := fun t => g t - spike n 8 t
  have div : Divisible 16 z := by
    intro x; change walsh n (fun t => g t - spike n 8 t) x % 16 = 0
    rw [walsh_sub,walsh_spike]; rcases signs_of_square _ (flat x) with h|h <;> rw [h] <;> decide
  have eql : oddWeight z = oddWeight g := by
    apply congrArg (total n); funext t
    by_cases h : t=origin n
    · subst t; simp only [z,spike_origin]; omega
    · simp only [z,spike_off _ _ _ h,Int.sub_zero]
  have min := odd_weight_minimum 4 _ div
  have no := no_twenty _ _ div
  change oddWeight z = 0 ∨ 16 ≤ oddWeight z at min
  rw [← eql]; exact ⟨min,no⟩

/-- Uniform unconditional restriction for each actual nonzero direction
of a 64-point signed Walsh-flat witness, in every ambient dimension. -/
theorem direction_restriction (n) (f : Cube (n+1) → Int) (hw : CubeWitness (n+1) f)
    (d : Cube (n+1)) (hd : d ≠ origin (n+1)) :
    let t := pairSum (n+1) (fun p => atMag 1 (f p)) d
    0 ≤ t ∧ t % 2 = 0 ∧ (t ≤ 24 ∨ t = 32) ∧ t ≠ 22 := by
  dsimp only
  let c := chooseAxis n d hd
  let g := fun t => f (c.pos t)
  let v := fold n g false
  have hw' := frame_witness c f hw
  have frame := frame_pairs c (fun t => atMag 1 (f t)) (headDir n) (head_nonzero n)
  rw [frame_head,head_pairs] at frame
  change pairsAt n 1 g = _ at frame
  have h := first_fold n g hw'.2.1 hw'.2.2.2 false
  obtain ⟨min,no⟩ := odd_flat_bounds v (flat_fold n g 64 hw'.2.2.2 false)
  have eq : oddWeight v = countMag n 1 v := by
    apply congrArg (total n); funext t
    rcases hw'.2.1 (false,t) with l|l|l <;> rcases hw'.2.1 (true,t) with r|r|r <;>
      simp [v,fold,g,l,r,atMag]
  have nn := count_nonneg n 2 v
  change 0 ≤ countMag n 2 (fold n g false) at nn
  change oddWeight v = countMag n 1 (fold n g false) at eq
  omega

end Walsh64.CapHigh
