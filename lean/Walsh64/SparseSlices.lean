import Walsh64.OddMoments

namespace Walsh64

theorem split_transform (n) (f : Cube n → Int) (y x : Cube n) :
    let p := walsh n (slice n f y 1) x
    let q := walsh n (slice n f y (-1)) x
    p+q = walsh n f x ∧ p-q = walsh n f (vxor n x y) := by
  have plus := walsh_add n (slice n f y 1) (slice n f y (-1)) x
  have minus := walsh_sub n (slice n f y 1) (slice n f y (-1)) x
  have hp : (fun t => slice n f y 1 t + slice n f y (-1) t) = f := by
    funext t; rcases character_sign n t y with h|h <;> simp [slice,h]
  have hm : (fun t => slice n f y 1 t - slice n f y (-1) t) =
      (fun t => f t * character n t y) := by
    funext t; rcases character_sign n t y with h|h <;> simp [slice,h]
  rw [hp] at plus; rw [hm,modulate] at minus
  exact ⟨plus.symm,minus.symm⟩

theorem slice_div_eight (n) (f : Cube n → Int) (flat : Flat64 n f)
    (y k) (hk : k = 1 ∨ k = -1) (x) : walsh n (slice n f y k) x % 8 = 0 := by
  have h := split_transform n f y x
  have p := signs_of_square _ (flat x)
  have q := signs_of_square _ (flat (vxor n x y))
  dsimp only at h; rcases hk with rfl|rfl <;> omega

private theorem total_at_origin (n) (g : Cube n → Int) : walsh n g (origin n) = total n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp [total,walsh,origin,ih]

theorem char_at_origin (n) (t : Cube n) : character n t (origin n) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => obtain ⟨b,t⟩ := t; simp [character,origin,ih]

theorem separates (n) (u v : Cube n) (hne : u ≠ v) :
    ∃ y, character n u y ≠ character n v y := by
  induction n with
  | zero => cases u; cases v; exact (hne rfl).elim
  | succ n ih =>
    obtain ⟨a,u⟩ := u; obtain ⟨b,v⟩ := v
    by_cases hab : a = b
    · subst b
      obtain ⟨y,hy⟩ := ih u v (fun he => hne (congrArg (fun z => (a,z)) he))
      exact ⟨(false,y),by simpa [character] using hy⟩
    · refine ⟨(true,origin n),?_⟩
      cases a <;> cases b <;> simp_all [character,char_at_origin]

private theorem sparse_even (n) (g : Cube n → Int)
    (div4 : ∀ x, walsh n g x % 4 = 0)
    (few : total n (fun t => g t % 2) ≤ 2) : ∀ t, g t % 2 = 0 := by
  let odd := fun t => decide (g t % 2 = 1)
  let xs := (cubeList n).filter odd
  have flag (t) : (if odd t then (1:Int) else 0) = g t % 2 := by
    by_cases h : g t % 2 = 1
    · simp [odd,h]
    · have h0 : g t % 2 = 0 := by omega
      simp [odd,h0]
  have hc := count_flags_list n odd
  rw [show (fun t => if odd t then (1:Int) else 0) = (fun t => g t % 2) from funext flag] at hc
  have len : (xs.length : Int) = total n (fun t => g t % 2) := by
    simpa only [xs, ← List.countP_eq_length_filter] using hc.symm
  have cut (y : Cube n) (k : Int) (hk : k = 1 ∨ k = -1) :
      xs.countP (fun t => decide (character n t y = k)) % 2 = 0 := by
    have hh := split_transform n g y (origin n)
    have h₁ := div4 (origin n); have h₂ := div4 (vxor n (origin n) y)
    dsimp only at hh
    have he : walsh n (slice n g y k) (origin n) % 2 = 0 := by rcases hk with rfl|rfl <;> omega
    rw [total_at_origin] at he
    let pred := fun t => decide (character n t y = k) && odd t
    have ht := count_flags_list n pred
    have hp := sum_parity n (slice n g y k) (fun t => if pred t then 1 else 0) (by
      intro t; by_cases hy : character n t y = k <;> by_cases ho : g t % 2 = 1 <;>
        simp [pred,odd,slice,hy,ho] <;> omega)
    change ((cubeList n).filter odd).countP _ % 2 = 0
    rw [List.countP_filter]
    change (cubeList n).countP pred % 2 = 0
    omega
  have even := cut (origin n) 1 (Or.inl rfl)
  simp only [char_at_origin,decide_true,List.countP_true] at even
  have nod : xs.Nodup := (cube_nodup n).filter odd
  have mem (t) : t ∈ xs ↔ g t % 2 = 1 := by simp [xs,odd,cube_mem]
  have listlemma (l : List (Cube n)) (short : l.length ≤ 2) (ev : l.length % 2 = 0)
      (nd : l.Nodup) (cuts : ∀ y k, k = 1 ∨ k = -1 →
        l.countP (fun t => decide (character n t y = k)) % 2 = 0) : l = [] := by
    match l with
    | [] => rfl
    | [_] => simp at ev
    | [u,v] =>
      have hne : u ≠ v := by simpa using nd
      obtain ⟨y,hy⟩ := separates n u v hne
      have bad := cuts y (character n u y) (character_sign n u y)
      simp [List.countP_cons,Ne.symm hy] at bad
    | _::_::_::_ => simp only [List.length_cons] at short; omega
  have nil := listlemma xs (by omega) even nod cut
  intro t
  have ht : t ∉ xs := by simp [nil]
  have hp : g t % 2 ≠ 1 := fun h => ht ((mem t).mpr h)
  omega

private theorem mul_walsh (n) (c : Int) (g : Cube n → Int) (x) :
    walsh n (fun t => c * g t) x = c * walsh n g x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨b,x⟩ := x; cases b <;> simp [walsh,ih,Int.mul_sub,Int.mul_add]

/-- All points of the active row lie in the affine hull of its odd
support. In any disjoint hyperplane slice the half-coefficients have a
Walsh transform divisible by four and at most two odd positions. -/
theorem active_hull {n} {a i : Cube n → Int} (rows : BranchPair n a i) (y : Cube n)
    (k : Int) (hk : k = 1 ∨ k = -1)
    (single : ∀ t, a t % 2 ≠ 0 → character n t y = k) :
    ∀ t, a t ≠ 0 → character n t y = k := by
  let s := slice n a y (-k)
  let g := fun t => s t / 2
  have opp : -k = 1 ∨ -k = -1 := by omega
  have residue (t) (hit : character n t y = -k) : a t % 2 = 0 := by
    by_cases ho : a t % 2 = 0
    · exact ho
    · have he := single t ho; omega
  have splitS : s = (fun t => 2*g t) := by
    funext t; by_cases hit : character n t y = -k
    · have hr := residue t hit
      simp only [g,s,slice,if_pos hit]; omega
    · simp [s,g,slice,hit]
  have div4 (x) : walsh n g x % 4 = 0 := by
    have h := slice_div_eight n a rows.activeFlat y (-k) opp x
    change walsh n s x % 8 = 0 at h
    rw [splitS,mul_walsh] at h; omega
  have bound : total n (fun t => g t % 2) ≤ countMag n 2 a := by
    apply total_mono; intro t
    by_cases hit : character n t y = -k
    · have hr := residue t hit
      rcases rows.activeValues t with (h|h|h)|(h|h)|(h|h) <;> simp [s,g,slice,hit,h,atMag] at hr ⊢
    · simp [g,s,slice,hit]; unfold atMag; split <;> decide
  have hn := rows.counts
  have even := sparse_even n g div4 (by omega)
  have small : mass n s ≤ 4*countMag n 4 a := by
    unfold countMag; rw [← total_mul]
    apply total_mono; intro t
    by_cases hit : character n t y = -k
    · have he := even t
      have hr := residue t hit
      rcases rows.activeValues t with (h|h|h)|(h|h)|(h|h) <;>
        simp [s,g,slice,hit,h,atMag] at hr he ⊢ <;> decide
    · simp [s,slice,hit]; unfold atMag; split <;> decide
  have z := small_slice_zero n a (fun x => signs_of_square _ (rows.activeFlat x)) y (-k) opp
    (by change mass n s < 8; have h := rows.quadruples; omega)
  intro t ht
  by_cases he : character n t y = k
  · exact he
  · have q := character_sign n t y
    have hneg : character n t y = -k := by omega
    exact (ht (by simpa [slice,hneg] using z t)).elim

end Walsh64
