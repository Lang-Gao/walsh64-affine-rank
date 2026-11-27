import Walsh64.AlignedDoubles

namespace Walsh64

def Flat64 (n) (f : Cube n → Int) : Prop :=
  ∀ x, walsh n f x * walsh n f x = 64

def PairCap (n) (f : Cube n → Int) : Prop :=
  ∀ d, d ≠ origin n → pairSum n (fun t => atMag 1 (f t)) d ≤ 6

def quad (v : Int) : Prop := v = 4 ∨ v = -4

/-- The two rows always come from the same second quotient. The three
alternatives give odd weight and the two counts of doubles, respectively. -/
structure BranchPair (n : Nat) (a i : Cube n → Int) : Prop where
  activeFlat : Flat64 n a
  inactiveFlat : Flat64 n i
  activeValues : ∀ t, signedOrZero (a t) ∨ doubled (a t) ∨ quad (a t)
  inactiveValues : ∀ t, signedOrZero (i t) ∨ doubled (i t)
  sameOdd : ∀ t, a t % 2 = i t % 2
  quadruples : countMag n 4 a = 1
  unionSpan : ∀ x c, (∀ t, a t ≠ 0 ∨ i t ≠ 0 → character n t x = c) → x = origin n
  counts :
    (countMag n 1 a = 48 ∧ countMag n 2 a = 0 ∧ countMag n 2 i = 4) ∨
    (countMag n 1 a = 44 ∧ countMag n 2 a = 1 ∧ countMag n 2 i = 5) ∨
    (countMag n 1 a = 40 ∧ countMag n 2 a = 2 ∧ countMag n 2 i = 6)

private def occ (u v : Int) := atMag 1 u + atMag 1 v

/-- Local double-counting inequality on the four original endpoints
over one pair of quotient fibers. The factor four is attained when both
fibers consist of two points in the chosen branch. -/
private theorem fiber_rectangle (u v z r : Int)
    (hu : signedOrZero u) (hv : signedOrZero v) (hz : signedOrZero z) (hr : signedOrZero r) :
    atMag 1 (u+v)*atMag 1 (z+r) + 4*(atMag 2 (u+v)*atMag 2 (z+r)) ≤ occ u v * occ z r := by
  rcases hu with h|h|h <;> rcases hv with j|j|j <;> rcases hz with k|k|k <;>
    rcases hr with l|l|l <;> subst u <;> subst v <;> subst z <;> subst r <;> decide

private theorem second_lift_bound (n) (f : Cube (n+2) → Int) (hs : ∀ t, signedOrZero (f t))
    (cap : PairCap (n+2) f) (e : Cube (n+1)) (he : e ≠ origin (n+1)) (c : Axis n e) (w : Cube n)
    (atW : ∀ (b : Bool) (t : Cube n), doubled (fold (n+1) f false (c.pos (b,t))) ↔ t = w) :
    pairsAt n 1 (fun t => fold (n+1) f false (c.pos t)) + 4 ≤ 12 := by
  let g := fun t => fold (n+1) f false (c.pos t)
  let s := fun t => atMag 1 (f t)
  let q := fun t => s (false,t) + s (true,t)
  have hf : (false,e) ≠ origin (n+2) := fun h => he (congrArg Prod.snd h)
  have ht : (true,e) ≠ origin (n+2) := fun h => Bool.noConfusion (congrArg Prod.fst h)
  have lim : pairSum (n+1) q e ≤ 12 := by
    have h := lift_sum (n+1) s e he
    have h₁ := cap (false,e) hf
    have h₂ := cap (true,e) ht
    change pairSum _ s (false,e) + pairSum _ s (true,e) = pairSum _ q e at h
    change pairSum _ s (false,e) ≤ 6 at h₁; change pairSum _ s (true,e) ≤ 6 at h₂
    omega
  have sumq := frame_pairs c q (headDir n) (head_nonzero n)
  rw [frame_head,head_pairs] at sumq
  have num : pairsAt n 2 g = 1 := by
    rw [← indicator_total w]; apply congrArg (total n); funext t
    by_cases eq : t = w
    · have h₀ := (atW false t).mpr eq; have h₁ := (atW true t).mpr eq
      change atMag 2 (g (false,t)) * atMag 2 (g (true,t)) = _
      change doubled (g (false,t)) at h₀; change doubled (g (true,t)) at h₁
      simp only [doubled] at h₀ h₁
      rw [show atMag 2 (g (false,t)) = 1 from if_pos h₀,
        show atMag 2 (g (true,t)) = 1 from if_pos h₁]
      simp [indicatorAt,eq]
    · have h₀ : ¬doubled (g (false,t)) := fun h => eq ((atW false t).mp h)
      change atMag 2 (g (false,t)) * atMag 2 (g (true,t)) = _
      unfold doubled at h₀; simp [atMag,h₀,indicatorAt,eq]
  have hstep : pairsAt n 1 g + 4*pairsAt n 2 g ≤
      total n (fun t => q (c.pos (false,t))*q (c.pos (true,t))) := by
    unfold pairsAt; rw [← total_mul,← total_add]
    apply total_mono
    intro t
    exact fiber_rectangle _ _ _ _ (hs (false,c.pos (false,t))) (hs (true,c.pos (false,t)))
      (hs (false,c.pos (true,t))) (hs (true,c.pos (true,t)))
  change pairsAt n 1 g + 4 ≤ 12
  omega

private theorem folded_span (n) (g : Cube (n+1) → Int)
    (h : FullAffine (n+1) (fun t => atMag 1 (g t))) (b : Bool) (x : Cube n) (k : Int)
    (constant : ∀ t, fold n g b t ≠ 0 ∨ fold n g (!b) t ≠ 0 → character n t x = k) :
    x = origin n := by
  have he : (false,x) = origin (n+1) := by
    apply h (false,x) k
    intro ⟨j,t⟩ ht
    have non : g (j,t) ≠ 0 := by intro hz; simp [atMag,hz] at ht
    have hn : fold n g b t ≠ 0 ∨ fold n g (!b) t ≠ 0 := by
      cases b <;> cases j <;> simp only [fold,Bool.not_true,Bool.not_false,
        Bool.false_eq_true,↓reduceIte] <;> omega
    simpa [character] using constant t hn
  exact congrArg Prod.snd he

theorem two_quotients (n) (f : Cube (n+2) → Int) (hw : CubeWitness (n+2) f)
    (cap : PairCap (n+2) f) (d : Cube (n+2)) (hd : d ≠ origin (n+2))
    (four : pairSum (n+2) (fun t => atMag 1 (f t)) d = 4) :
    ∃ a i : Cube n → Int, BranchPair n a i := by
  let c₁ := chooseAxis (n+1) d hd
  let f₁ := fun t => f (c₁.pos t)
  have hw₁ := frame_witness c₁ f hw
  have h4 : pairsAt (n+1) 1 f₁ = 4 := by
    have h := frame_pairs c₁ (fun t => atMag 1 (f t)) (headDir (n+1)) (head_nonzero _)
    rwa [frame_head,head_pairs,four] at h
  have cap₁ : PairCap (n+2) f₁ := by
    intro v hv
    rw [frame_pairs c₁ (fun t => atMag 1 (f t)) v hv]
    exact cap _ (fun h => hv ((frame_zero_iff c₁ v).mp h))
  let v := fold (n+1) f₁ false
  have first := first_fold (n+1) f₁ hw₁.2.1 hw₁.2.2.2 false
  have ns : countMag (n+1) 1 v = 56 := by change countMag _ 1 (fold _ f₁ false) = 56; omega
  have nd : countMag (n+1) 2 v = 2 := by change countMag _ 2 (fold _ f₁ false) = 2; omega
  obtain ⟨e,c,w,he,atW⟩ := align_two n v nd
  let g := fun t => v (c.pos t)
  have values (t) : signedOrZero (g t) ∨ doubled (g t) := by
    rcases hw₁.2.1 (false,c.pos t) with l|l|l <;> rcases hw₁.2.1 (true,c.pos t) with r|r|r <;>
      change signedOrZero (f (c₁.pos (false,c.pos t)) + f (c₁.pos (true,c.pos t))) ∨ _ <;>
      simp [g,v,fold,f₁,signedOrZero,doubled,l,r]
  have flat (x) : walsh (n+1) g x * walsh (n+1) g x = 64 := by
    have z := frame_walsh c v x
    change walsh _ g x = _ at z; rw [z]
    exact flat_fold _ f₁ 64 hw₁.2.2.2 false _
  have nsg : countMag (n+1) 1 g = 56 := (frame_total c (fun t => atMag 1 (v t))).trans ns
  obtain ⟨fib,b,ha,hi⟩ := select_active n g w values atW
  let a := fold n g b
  let i := fold n g (!b)
  have numbers := second_fold n g b fib flat nsg ha hi
  have hb := second_lift_bound n f₁ hw₁.2.1 cap₁ e he c w atW
  change pairsAt n 1 g + 4 ≤ 12 at hb
  refine ⟨a,i,flat_fold _ g 64 flat b,flat_fold _ g 64 flat (!b),?_,?_,?_,ha,?_,?_⟩
  · intro t
    rcases fib t with ⟨l,r⟩|⟨l,r⟩
    · rcases l with l|l|l <;> rcases r with r|r|r <;> cases b <;>
        simp [a,fold,l,r,signedOrZero,doubled,quad]
    · rcases l with l|l <;> rcases r with r|r <;> cases b <;>
        simp [a,fold,l,r,signedOrZero,doubled,quad]
  · intro t
    have h0 : atMag 4 (i t) = 0 := by
      apply Classical.byContradiction
      intro h
      have hpos : 1 ≤ countMag n 4 i := by
        rw [← indicator_total t]; apply total_mono
        intro s
        by_cases eq : s = t
        · subst s; simp only [indicatorAt,if_pos rfl]
          unfold atMag at h ⊢
          by_cases eq4 : i t = 4 ∨ i t = -4 <;> simp [eq4] at h ⊢
        · simp only [indicatorAt,if_neg eq]; unfold atMag; split <;> decide
      change countMag n 4 i = 0 at hi; omega
    rcases fib t with ⟨l,r⟩|⟨l,r⟩
    · rcases l with l|l|l <;> rcases r with r|r|r <;> cases b <;>
        simp [i,fold,l,r,signedOrZero,doubled]
    · rcases l with l|l <;> rcases r with r|r <;> cases b <;>
        simp_all [i,fold,l,r,signedOrZero,doubled,atMag]
  · intro t; cases b <;> simp only [a,i,fold,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,↓reduceIte] <;> omega
  · exact folded_span n g (frame_full c _ (first_singletons_span _ f₁ hw₁ h4)) b
  · have hn := count_nonneg n 2 a
    change countMag n 1 a = _ ∧ countMag n 1 i = _ ∧
      2*countMag n 2 a = _ ∧ 2*countMag n 2 i = _ at numbers
    omega

end Walsh64
