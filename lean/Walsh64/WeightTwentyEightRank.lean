import Walsh64.WeightTwentyEightCuts

namespace Walsh64.WeightTwentyEight
open PlaneRank CapHigh

noncomputable def ann {n} (xs : List (Cube n)) (y : Cube n) : Int := by
  classical exact if ∀ p ∈ xs, character n p y = 1 then 1 else 0

private theorem shift_total (n) (f : Cube n → Int) (p : Cube n) :
    total n (fun t => f (vxor n p t)) = total n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨b,p⟩ := p
    have l := ih (fun t => f (false,t)) p
    have r := ih (fun t => f (true,t)) p
    cases b <;> simp [total,vxor,Int.add_comm] <;> omega

theorem annihilator_rank {n} (xs : List (Cube n)) :
    total n (ann xs) * (2:Int)^rank xs = 2^n := by
  classical
  induction xs with
  | nil => simpa [ann,rank] using total_one n
  | cons p xs ih =>
    rw [rank_cons]
    by_cases mem : InSpan xs p
    · rw [if_pos mem]
      have e : ann (p::xs) = ann xs := by
        funext y
        by_cases ok : ∀ t ∈ xs, character n t y=1
        · simp [ann,ok,char_on_span ok mem]
        · simp [ann,ok]
      rwa [e]
    · rw [if_neg mem]
      obtain ⟨v,on,off⟩ := separating xs p mem
      have cut (y : Cube n) : ann (p::xs) y + ann (p::xs) (vxor n v y) = ann xs y := by
        have invariant : (∀ t ∈ xs, character n t (vxor n v y)=1) ↔ ∀ t ∈ xs, character n t y=1 := by
          constructor <;> intro h t ht
          · simpa [character_xor,on t ht] using h t ht
          · simp [character_xor,on t ht,h t ht]
        by_cases h : ∀ t ∈ xs, character n t y=1
        · have same := invariant.mpr h
          have eq (w : Cube n) : ann (p::xs) w = if character n p w=1 then ann xs w else 0 := by
            by_cases hit : character n p w=1 <;> simp [ann,hit]
          rw [eq,eq,show ann xs y=1 from if_pos h,show ann xs (vxor n v y)=1 from if_pos same,character_xor,off]
          rcases character_sign n p y with e|e <;> rw [e] <;> decide
        · have no := mt invariant.mp h
          simp only [ann,List.forall_mem_cons,if_neg h,if_neg no]
          simp [h,no]
      have z := congrArg (total n) (funext cut)
      rw [total_add,shift_total] at z
      rw [Nat.add_one,Int.pow_succ,← ih,← z,Int.add_mul]
      rw [←Int.mul_assoc]; omega

private noncomputable def uniform {n} (xs : List (Cube n)) (y : Cube n) :=
  ann (xs.map lift) (false,y) + ann (xs.map lift) (true,y)

theorem uniform_rank {n} (xs : List (Cube n)) :
    total n (uniform xs) * (2:Int)^hRank xs = 2*2^n := by
  have h := annihilator_rank (xs.map lift)
  change (total n _ + total n _)* (2:Int)^hRank xs = (2:Int)^(n+1) at h
  rw [←total_add,Int.pow_succ,Int.mul_comm ((2:Int)^n) 2] at h
  exact h

private theorem uniform_pos {n} {xs : List (Cube n)} {y : Cube n}
    (sg : Int) (sign : sg=1 ∨ sg= -1) (on : ∀ p ∈ xs, character n p y=sg) :
    1 ≤ uniform xs y := by
  classical
  have nonneg (b : Bool) : 0 ≤ ann (xs.map lift) (b,y) := by unfold ann; split <;> decide
  rcases sign with rfl|rfl
  · have z : ann (xs.map lift) (false,y)=1 := by
      unfold ann; apply if_pos; intro v hv; obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hv
      simpa [lift,character] using on p hp
    unfold uniform; rw [z]; have h := nonneg true; omega
  · have z : ann (xs.map lift) (true,y)=1 := by
      unfold ann; apply if_pos; intro v hv; obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hv
      simp [lift,character,on p hp]
    unfold uniform; rw [z]; have h := nonneg false; omega

theorem uniform_nonneg {n} (xs : List (Cube n)) (y) : 0 ≤ uniform xs y := by
  unfold uniform ann
  split <;> split <;> decide

private theorem constant_transform {n} (f : Cube n → Int) (y : Cube n)
    (nvar : ¬ ∃ p q, f p≠0 ∧ f q≠0 ∧ character n p y ≠ character n q y) :
    ∃ sg : Int, (sg=1 ∨ sg= -1) ∧ 1 ≤ uniform (foldSupport f) y ∧
        walsh n f y = sg * total n f := by
  classical
  have constant : ∃ sg, (sg=1 ∨ sg= -1) ∧ ∀ t ∈ foldSupport f, character n t y=sg := by
    by_cases ex : ∃ p, f p≠0
    · obtain ⟨p,hp⟩ := ex
      exact ⟨_,character_sign n p y,fun t ht => Classical.byContradiction
        (fun h => nvar ⟨t,p,(mem_foldSupport f t).mp ht,hp,h⟩)⟩
    · exact ⟨1,Or.inl rfl,fun t ht => (ex ⟨t,(mem_foldSupport f t).mp ht⟩).elim⟩
  obtain ⟨sg,hs,on⟩ := constant
  refine ⟨sg,hs,uniform_pos sg hs on,?_⟩
  rw [walsh_expansion,← total_list,←total_mul]
  apply congrArg (total n); funext t
  by_cases z : f t=0
  · simp [z]
  · rw [on t ((mem_foldSupport _ _).mpr z),Int.mul_comm]

theorem mean_square_bound {n} (f : Cube n → Int) (small extra : Int)
    (point : ∀ y, walsh n f y * walsh n f y ≤ small + extra*uniform (foldSupport f) y) :
    (2:Int)^n * energy n f ≤ small*2^n + extra * total n (uniform (foldSupport f)) := by
  have z := total_mono n _ _ point
  rw [sum_squares,total_add,total_mul] at z
  have eq := total_mul n small (fun _ => 1)
  simp only [Int.mul_one,total_one] at eq
  rwa [eq] at z

theorem uniform_budget {n} (xs : List (Cube n)) (k : Nat) (h : k ≤ hRank xs) :
    total n (uniform xs) * (2:Int)^k ≤ 2*2^n := by
  have pos : 0 ≤ total n (uniform xs) := by
    rw [← total_zero n]; exact total_mono n _ _ (uniform_nonneg xs)
  have le : (2:Int)^k ≤ 2^hRank xs := by
    exact_mod_cast (Nat.pow_le_pow_right (n:=2) (by decide) h)
  rw [← uniform_rank xs]; exact Int.mul_le_mul_of_nonneg_left le pos

theorem weighted_labels {n} (μ : Cube n → Int) (nonneg : ∀ t, 0 ≤ μ t)
    (wt : total n μ=10) (far : ∀ y, (∃ p q, μ p≠0 ∧ μ q≠0 ∧ character n p y ≠ character n q y) →
      walsh n μ y=2 ∨ walsh n μ y= -2) :
    hRank (foldSupport μ) ≤ 4 ∨ ∀ t, μ t=0 ∨ μ t=1 := by
  by_cases low : hRank (foldSupport μ) ≤ 4
  · exact Or.inl low
  · have plane := uniform_budget (foldSupport μ) 5 (by omega)
    have bound := mean_square_bound μ 4 96 (by
      intro y
      by_cases v : ∃ p q, μ p≠0 ∧ μ q≠0 ∧ character n p y ≠ character n q y
      · have pos := uniform_nonneg (foldSupport μ) y
        rcases far y v with e|e <;> rw [e] <;> omega
      · obtain ⟨sg,h,one,eq⟩ := constant_transform μ y v
        rcases h with rfl|rfl <;> rw [eq,wt] <;> omega)
    change total n (uniform (foldSupport μ)) * 32 ≤ _ at plane
    have le : (2:Int)^n * energy n μ ≤ (2:Int)^n * 10 := by omega
    have en := Int.le_of_mul_le_mul_left le (Int.pow_pos (by decide : (0:Int)<2))
    right; intro t
    apply Classical.byContradiction; intro bad
    have big : 2 ≤ μ t := by have := nonneg t; omega
    have more : total n (fun v => μ v + indicatorAt t v) ≤ energy n μ := by
      rw [energy_sum]; apply total_mono; intro v
      by_cases h : v=t
      · subst v; simp [indicatorAt]; have z := Int.mul_le_mul_of_nonneg_right big (nonneg t); omega
      · simp only [indicatorAt,if_neg h,Int.add_zero]
        by_cases z : μ v=0
        · simp [z]
        · have a : 1 ≤ μ v := by have := nonneg v; omega
          simpa using Int.mul_le_mul_of_nonneg_right a (nonneg v)
    rw [total_add,indicator_total,wt] at more
    omega

private theorem slice_pos {n} (g : Cube n → Int) (y t : Cube n) (odd : g t%2=1) :
    1 ≤ oddWeight (slice n g y (character n t y)) := by
  rw [←indicator_total t]; apply total_mono; intro z
  by_cases e : z=t
  · subst z; simp [indicatorAt,slice,odd]
  · simp [indicatorAt,e]; omega

/-- If a 28-point support admits no cut of size eight, its affine rank is
at most six. This uses the squared Walsh sum on its affine span. -/
theorem eight_flat_cut_or_low {n} (g : Cube n → Int) (div : Divisible 16 g) (wt : oddWeight g=28) :
    hRank (foldOddSupport g) ≤ 7 ∨
    ∃ (y : Cube n) (k : Int), (k=1 ∨ k= -1) ∧ oddWeight (slice n g y k)=8 ∧
       oddWeight (slice n g y (-k))=20 ∧ CapTwentyFour.AffineFlat (slice n g y k) 3 := by
  by_cases ex : ∃ (y : Cube n) (k : Int), (k=1 ∨ k= -1) ∧ oddWeight (slice n g y k)=8
  · obtain ⟨y,k,hk,h⟩ := ex
    right; refine ⟨y,k,hk,h,?_,CapTwentyFour.minimum_flat 3 _ (slice_half 8 g div y k hk) h⟩
    have split := split_weight g y
    rcases hk with rfl|rfl <;> (try simp only [Int.neg_neg]) <;> omega
  · left; apply Classical.byContradiction; intro high
    let f := fun t => g t%2
    have wtF : total n f=28 := wt
    have support : foldSupport f = foldOddSupport g := by
      unfold foldSupport foldOddSupport; apply List.filter_congr; intro t _
      dsimp only [f]; by_cases h : g t%2=1 <;> simp [h,show g t%2≠0 ↔ g t%2=1 by omega]
    have en : energy n f=28 := by
      rw [energy_sum,←wtF]; apply congrArg (total n); funext t
      have e : f t=0 ∨ f t=1 := by dsimp [f]; omega
      rcases e with h|h <;> rw [h] <;> decide
    have est := mean_square_bound f 16 768 (by
      intro y
      by_cases v : ∃ p q, f p≠0 ∧ f q≠0 ∧ character n p y ≠ character n q y
      · obtain ⟨p,q,hp,hq,neq⟩ := v
        have pz := slice_pos g y p (by change g p%2≠0 at hp; omega)
        have qz := slice_pos g y q (by change g q%2≠0 at hq; omega)
        have a := cut_options g div wt y 1 (Or.inl rfl)
        have b := cut_options g div wt y (-1) (Or.inr rfl)
        have aa : oddWeight (slice n g y 1) ≠ 8 := fun h => ex ⟨y,1,Or.inl rfl,h⟩
        have bb : oddWeight (slice n g y (-1)) ≠ 8 := fun h => ex ⟨y,-1,Or.inr rfl,h⟩
        have sum := split_weight g y
        have bi := bias g y; change walsh n f y = _ at bi
        dsimp only at a b
        have vals : walsh n f y= -4 ∨ walsh n f y=0 ∨ walsh n f y=4 := by
          rcases character_sign n p y with ph|ph <;> rcases character_sign n q y with qh|qh <;>
            rw [ph] at pz neq <;> rw [qh] at qz neq <;> omega
        have pos := uniform_nonneg (foldSupport f) y
        rcases vals with z|z|z <;> rw [z] <;> omega
      · obtain ⟨sg,hs,one,eq⟩ := constant_transform f y v
        rcases hs with rfl|rfl <;> rw [eq,wtF] <;> omega)
    have u := uniform_budget (foldSupport f) 8 (by rw [support]; omega)
    change total n (uniform (foldSupport f))*256 ≤ _ at u
    rw [en] at est
    have pos : 0 < (2:Int)^n := Int.pow_pos (by decide)
    omega

end Walsh64.WeightTwentyEight