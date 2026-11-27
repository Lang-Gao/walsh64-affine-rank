import Walsh64.PlaneRank
import Walsh64.CapTen
import Walsh64.SpanQuotient

/-! Parity in outer cosets of a folded signed spectrum. -/
namespace Walsh64.CapMiddle

private theorem corr_sum (n) (a b : Cube n → Int) (w : Cube n) :
    corr n a b w = total n (fun t => a t * b (vxor n t w)) := by
  induction n with
  | zero => cases w; rfl
  | succ n ih =>
    obtain ⟨c,w⟩ := w
    cases c <;> simp [corr,total,vxor,ih]

private theorem assoc_corr (n) (a b c : Cube n → Int) :
    corr n (corr n a b) c = corr n a (corr n b c) :=
  funext (walsh_injective n _ _ (fun x => by simp only [walsh_corr,Int.mul_assoc]))

private theorem spike_indicator (n) (t : Cube n) :
    spike n 1 t = if t = origin n then 1 else 0 := by
  by_cases h : t = origin n
  · simp [h,spike_origin]
  · simp [h,spike_off n 1 t h]

private theorem square_residue (n) (b : Cube n → Int) (w : Cube n) :
    corr n b b w % 2 = (if w = origin n then total n b % 2 else 0) := by
  by_cases h : w = origin n
  · subst w
    simp only [corr_origin,↓reduceIte,energy_sum]
    apply sum_parity
    intro t
    rw [Int.mul_emod]
    have h := Int.emod_nonneg (b t) (by decide : (2:Int) ≠ 0)
    have j := Int.emod_lt_of_pos (b t) (by decide : (0:Int)<2)
    rcases show b t % 2 = 0 ∨ b t % 2 = 1 by omega with e|e <;> simp [e]
  · rw [if_neg h,corr_double n b w h]; omega

/-- A convolution over the binary cube with odd augmentation is a unit
modulo two: its square is a point mass. -/
theorem even_of_annihilator {n} (a b : Cube n → Int)
    (vanish : ∀ w, corr n a b w % 2 = 0) (witness : ∃ t, a t % 2 = 1) :
    total n b % 2 = 0 := by
  apply Classical.byContradiction
  intro bad
  have odd : total n b % 2 = 1 := by omega
  have square : (fun w => corr n b b w % 2) = spike n 1 := by
    funext w; rw [square_residue,odd,spike_indicator]
  have left : (fun w => corr n a b w % 2) = fun _ => 0 := funext vanish
  have kill (w : Cube n) : corr n (corr n a b) b w % 2 = 0 := by
    rw [←corr_mod,left,corr_sum]
    simp [total_zero]
  have unit : corr n (fun t => a t % 2) (spike n 1) = fun t => a t % 2 :=
    funext (walsh_injective n _ _ (fun x => by simp [walsh_corr,walsh_spike]))
  obtain ⟨w,hw⟩ := witness
  have h := kill w
  rw [assoc_corr,←corr_mod,square,unit] at h
  change (a w % 2) % 2 = 0 at h
  rw [hw] at h
  contradiction

/-- If one side of a frequency hyperplane is twice an integer row, its
half-coefficients annihilate the opposite row in the integral group ring. -/
theorem half_cross_zero {n} {f : Cube n → Int} (flat : Flat64 n f) (y : Cube n)
    (b : Cube n → Int) (double : ∀ t, slice n f y (-1) t = b t + b t) :
    ∀ w, corr n (slice n f y 1) b w = 0 := by
  apply walsh_injective n _ (fun _ => 0)
  intro x
  rw [walsh_corr,walsh_zero]
  have h := complementary_flat_slices flat y x
  dsimp only at h
  rw [funext double,walsh_add] at h
  rcases h with ⟨h,_⟩|⟨h,_⟩
  · simp [h]
  · have : walsh n b x = 0 := by omega
    simp [this]

/-- All odd coefficients on the positive side lie in one fiber of a
linear map. Each fiber of the halved negative side then has even signed
sum. For a ternary half-row this counts its support modulo two. -/
theorem outer_bucket_even {n k} {f : Cube n → Int} (flat : Flat64 n f) (y : Cube n)
    (b : Cube n → Int) (double : ∀ t, slice n f y (-1) t = b t + b t)
    (proj : Cube n → Cube k) (linear : ∀ t w, proj (vxor n t w) = vxor k (proj t) (proj w))
    (u : Cube k) (single : ∀ t, slice n f y 1 t % 2 = 1 → proj t = u)
    (nonempty : ∃ t, slice n f y 1 t % 2 = 1) (z : Cube k) :
    total n (fun t => if proj t = z then b t else 0) % 2 = 0 := by
  let a := slice n f y 1
  have zero := half_cross_zero flat y b double
  apply even_of_annihilator a _ _ nonempty
  intro w
  rw [corr_sum]
  by_cases hz : vxor k u (proj w) = z
  · have same := sum_parity n
      (fun t => a t * (if proj (vxor n t w) = z then b (vxor n t w) else 0))
      (fun t => a t * b (vxor n t w)) (fun t => by
        by_cases h : a t % 2 = 1
        · simp [linear,single t h,hz]
        · have e : a t % 2 = 0 := by omega
          by_cases cond : proj (vxor n t w) = z <;> simp [cond,Int.mul_emod (a t) _ 2,e])
    rw [same,←corr_sum,zero,Int.zero_emod]
  · have same := sum_parity n
      (fun t => a t * (if proj (vxor n t w) = z then b (vxor n t w) else 0))
      (fun _ => 0) (fun t => by
        by_cases h : a t % 2 = 1
        · simp [linear,single t h,hz]
        · have e : a t % 2 = 0 := by omega
          by_cases cond : proj (vxor n t w) = z <;> simp [cond,Int.mul_emod (a t) _ 2,e])
    rw [same,total_zero,Int.zero_emod]


/-- Pair the original points inside each nonzero fiber; the permutation
retains both physical endpoints, including their signs and coordinates. -/
theorem pair_outer_fibers {α : Type} {k} (proj : α → Cube k) (xs : List α)
    (even : ∀ z, z ≠ origin k → xs.countP (fun p => decide (proj p = z)) % 2 = 0) :
    ∃ (inside : List α) (pairs : List (α × α)),
      xs.Perm (inside ++ pairs.flatMap (fun ab => [ab.1,ab.2])) ∧
      (∀ p ∈ inside, proj p = origin k) ∧
      (∀ ab ∈ pairs, proj ab.1 = proj ab.2 ∧ proj ab.1 ≠ origin k) := by
  classical
  induction len : xs.length using Nat.strongRecOn generalizing xs with
  | ind size ih =>
    cases xs with
    | nil => exact ⟨[],[],.nil,by simp,by simp⟩
    | cons p tail =>
      by_cases zero : proj p = origin k
      · have ev (z) (nz : z ≠ origin k) :
            tail.countP (fun p => decide (proj p = z)) % 2 = 0 := by
          simpa [List.countP_cons,zero,Ne.symm nz] using even z nz
        obtain ⟨inside,pairs,perm,good,matched⟩ := ih tail.length (by rw [← len]; simp) tail ev rfl
        refine ⟨p::inside,pairs,perm.cons p,?_,matched⟩
        simp only [List.mem_cons]; rintro t (rfl|hh); exact zero; exact good t hh
      · have cp := even (proj p) zero
        simp [List.countP_cons] at cp
        have pos : 0 < tail.countP (fun q => decide (proj q = proj p)) := by omega
        obtain ⟨q,hq,hpq⟩ := List.countP_pos_iff.mp pos
        have eqp : proj q = proj p := of_decide_eq_true hpq
        have perm := List.perm_cons_erase hq
        have ev (z) (nz : z ≠ origin k) :
            (tail.erase q).countP (fun p => decide (proj p = z)) % 2 = 0 := by
          have hv := even z nz
          rw [List.countP_cons,perm.countP_eq, List.countP_cons] at hv
          by_cases e : proj p = z <;> simp [eqp,e] at hv <;> omega
        have shorter : (tail.erase q).length < size := by
          rw [List.length_erase_of_mem hq,←len]; simp; omega
        obtain ⟨inside,pairs,hperm,good,matched⟩ := ih _ shorter _ ev rfl
        have reordered := (perm.cons p).trans ((hperm.cons q).cons p)
        refine ⟨inside,(p,q)::pairs,?_,good,?_⟩
        · apply reordered.trans
          exact (List.perm_middle.symm.cons p).trans List.perm_middle.symm
        · intro ab hab; rcases List.mem_cons.mp hab with rfl|hh
          · exact ⟨eqp.symm,zero⟩
          · exact matched _ hh


open PlaneRank

private theorem rank_length {k} (xs : List (Cube k)) : rank xs ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons p xs ih => rw [rank_cons,List.length_cons]; split <;> omega

private theorem cut_rank {k} (xs : List (Cube k))
    (cuts : ∀ y, xs.countP (fun z => decide (character k z y = -1)) ≠ 1) :
    rank xs = 0 ∨ rank xs + 1 ≤ xs.length := by
  cases xs with
  | nil => exact .inl rfl
  | cons p xs =>
    right
    have hp : InSpan xs p := by
      apply Classical.byContradiction
      intro absent
      obtain ⟨y,hy,neg⟩ := separating xs p absent
      have none : xs.countP (fun z => decide (character k z y = -1)) = 0 := by
        apply List.countP_eq_zero.mpr
        intro t ht
        simp [hy t ht]
      apply cuts y
      simp [List.countP_cons,neg,none]
    simpa [rank_cons,hp] using rank_length xs

theorem pairing_stats {α : Type} {k} (proj : α → Cube k) (xs inside : List α) (pairs : List (α × α))
    (perm : xs.Perm (inside ++ pairs.flatMap (fun ab => [ab.1,ab.2])))
    (hin : ∀ p ∈ inside, proj p = origin k)
    (hpair : ∀ ab ∈ pairs, proj ab.1 = proj ab.2 ∧ proj ab.1 ≠ origin k)
    (cuts : ∀ y, xs.countP (fun p => decide (character k (proj p) y = -1)) ≠ 2) :
    let labels := pairs.map (fun ab => proj ab.1)
    rank (xs.map proj) ≤ rank labels ∧
    (∀ y, labels.countP (fun z => decide (character k z y = -1)) ≠ 1) ∧
    xs.length = inside.length + 2 * labels.length := by
  let labels := pairs.map (fun ab => proj ab.1)
  have le : rank (xs.map proj) ≤ rank labels := by
    apply rank_mono
    intro t ht
    obtain ⟨p,hm,rfl⟩ := List.mem_map.mp ht
    rcases List.mem_append.mp (perm.mem_iff.mp hm) with inert|active
    · rw [hin _ inert]; exact .zero
    · obtain ⟨ab,hab,he⟩ := List.mem_flatMap.mp active
      have hmem : proj ab.1 ∈ labels := List.mem_map.mpr ⟨ab,hab,rfl⟩
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl|rfl
      · exact .point hmem
      · exact .point ((hpair ab hab).1 ▸ hmem)
  have twice (y) : xs.countP (fun p => decide (character k (proj p) y = -1)) =
      2 * labels.countP (fun z => decide (character k z y = -1)) := by
    let pred := fun p => decide (character k (proj p) y = -1)
    have z : inside.countP pred = 0 := by
      apply List.countP_eq_zero.mpr
      intro t ht
      simp [pred,hin _ ht,char_zero]
    change xs.countP pred = _
    rw [perm.countP_eq,List.countP_append,z,Nat.zero_add]
    change _ = 2 * (pairs.map (fun ab => proj ab.1)).countP _
    clear le perm labels cuts
    induction pairs with
    | nil => rfl
    | cons ab pairs ih =>
      have e := (hpair ab (.head _)).1
      have h := ih (fun q hq => hpair q (.tail _ hq))
      simp only [List.flatMap_cons,List.cons_append,List.nil_append,List.countP_cons,
        List.map_cons,pred,←e] at *
      split <;> omega
  have cf : ∀ y, labels.countP (fun z => decide (character k z y = -1)) ≠ 1 := by
    intro y bad; exact cuts y (by rw [twice,bad])
  have size : xs.length = inside.length + 2 * labels.length := by
    have eq := perm.length_eq
    have ln (ps : List (α × α)) : (ps.flatMap (fun ab => [ab.1,ab.2])).length = 2 * ps.length := by
      induction ps with
      | nil => rfl
      | cons p ps ih => simp [ih,Nat.mul_add]
    simp only [List.length_append,ln] at eq
    simp only [labels,List.length_map]; omega
  exact ⟨le,cf,size⟩

/-- An even outer fiber accounts for two physical points per half-label.
Every nonempty dual cut has at least four physical points. Consequently
a positive projected rank r requires at least 2r+2 physical points. -/
theorem paired_rank_bound {α : Type} {k} (proj : α → Cube k) (xs : List α)
    (even : ∀ z, z ≠ origin k → xs.countP (fun p => decide (proj p = z)) % 2 = 0)
    (cuts : ∀ y, xs.countP (fun p => decide (character k (proj p) y = -1)) ≠ 2) :
    rank (xs.map proj) = 0 ∨ 2 * rank (xs.map proj) + 2 ≤ xs.length := by
  obtain ⟨inside,pairs,perm,hin,hpair⟩ := pair_outer_fibers proj xs even
  obtain ⟨le,cf,size⟩ := pairing_stats proj xs inside pairs perm hin hpair cuts
  rcases cut_rank _ cf with h|h
  · exact .inl (by omega)
  · right; omega

private theorem xor_right_zero (n) (t : Cube n) : vxor n t (origin n) = t := by
  induction n with
  | zero => cases t; rfl
  | succ n ih => obtain ⟨b,t⟩ := t; simp [vxor,origin,ih]

private theorem symmetric_char (n) (v x : Cube n) : character n v x = character n x v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a,v⟩ := v; obtain ⟨b,x⟩ := x
    cases a <;> cases b <;> simp [character,ih v x]

private theorem char_add (n) (p q x : Cube n) :
    character n (vxor n p q) x = character n p x * character n q x := by
  rw [symmetric_char,character_xor,symmetric_char n x p,symmetric_char n x q]

/-- Pull a dual character back along an arbitrary binary linear map. -/
theorem pull_character {n k} (proj : Cube n → Cube k)
    (linear : ∀ t w, proj (vxor n t w) = vxor k (proj t) (proj w)) (y : Cube k) :
    ∃ x, ∀ t, character n t x = character k (proj t) y := by
  induction n with
  | zero =>
    have e := linear () ()
    change proj () = vxor k (proj ()) (proj ()) at e
    rw [(xor_origin_iff k _ _).2 rfl] at e
    exact ⟨(),fun t => by cases t; simp [e,char_zero,character]⟩
  | succ n ih =>
    let p := fun t => proj (false,t)
    have lin : ∀ t w, p (vxor n t w) = vxor k (p t) (p w) :=
      fun t w => linear (false,t) (false,w)
    obtain ⟨x,hx⟩ := ih p lin
    have shift (t : Cube n) : proj (true,t) = vxor k (p t) (proj (true,origin n)) := by
      simpa only [vxor,Bool.false_xor,xor_right_zero] using linear (false,t) (true,origin n)
    rcases character_sign k (proj (true,origin n)) y with h|h
    · refine ⟨(false,x),?_⟩
      rintro ⟨b,t⟩; cases b
      · exact hx t
      · rw [shift,char_add,h,←hx]; simp [character]
    · refine ⟨(true,x),?_⟩
      rintro ⟨b,t⟩; cases b
      · exact hx t
      · rw [shift,char_add,h,←hx]; simp [character]

private theorem double_count {n} (f : Cube n → Int) (p : Cube n → Bool) :
    ((foldDoubleSupport f).countP p : Int) =
      total n (fun t => if p t && decide (f t = 2 ∨ f t = -2) then 1 else 0) := by
  rw [foldDoubleSupport,List.countP_filter,count_flags_list]

private theorem split_for_outer {n k} {f : Cube n → Int} (proj : Cube n → Cube k)
    (single : ∀ t, f t % 2 = 1 → proj t = origin k) (x : Cube n) (y : Cube k)
    (dual : ∀ t, character n t x = character k (proj t) y) :
    (∀ t, slice n f x (-1) t = slice n f x (-1) t / 2 + slice n f x (-1) t / 2) ∧
    (∀ t, slice n f x 1 t % 2 = 1 ↔ f t % 2 = 1) := by
  have pos (t) (odd : f t % 2 = 1) : character n t x = 1 := by
    rw [dual,single _ odd,char_zero]
  constructor
  · intro t
    by_cases s : character n t x = -1
    · have h : f t % 2 ≠ 1 := fun odd => by have := pos t odd; omega
      simp only [slice,s,↓reduceIte]; omega
    · simp [slice,s]
  · intro t
    by_cases s : character n t x = 1
    · simp [slice,s]
    · have h : f t % 2 ≠ 1 := fun odd => s (pos t odd)
      simp [slice,s,h]

/-- The actual doubled frequencies of a folded amplitude-eight row can
be paired in every nonzero coset of a quotient killing the odd support. -/
theorem folded_outer_even {n k} {f : Cube n → Int} (flat : Flat64 n f)
    (values : ∀ t, signedOrZero (f t) ∨ doubled (f t)) (proj : Cube n → Cube k)
    (linear : ∀ t w, proj (vxor n t w) = vxor k (proj t) (proj w))
    (single : ∀ t, f t % 2 = 1 → proj t = origin k)
    (odd : ∃ t, f t % 2 = 1) (z) (nz : z ≠ origin k) :
    (foldDoubleSupport f).countP (fun p => decide (proj p = z)) % 2 = 0 := by
  obtain ⟨y,hy⟩ := separates k z (origin k) nz
  rw [char_zero] at hy
  have neg := (character_sign k z y).resolve_left hy
  obtain ⟨x,hx⟩ := pull_character proj linear y
  obtain ⟨dbl,sg⟩ := split_for_outer proj single x y hx
  obtain ⟨w,hw⟩ := odd
  have even := outer_bucket_even flat x _ dbl proj linear (origin k)
    (fun t h => single t ((sg t).1 h)) ⟨w,(sg w).2 hw⟩ z
  let test := fun t => decide (proj t = z)
  have same := sum_parity n
    (fun t => if proj t = z then slice n f x (-1) t / 2 else 0)
    (fun t => if test t && decide (f t = 2 ∨ f t = -2) then 1 else 0) (fun t => by
      by_cases e : proj t = z
      · have hn : character n t x = -1 := by rw [hx,e,neg]
        have no : f t % 2 ≠ 1 := fun h => nz (e ▸ single _ h)
        rcases values t with (h|h|h)|(h|h) <;> simp [h] at no <;> simp [test,e,slice,hn,h]
      · simp [test,e])
  rw [←double_count] at same
  change (foldDoubleSupport f).countP test % 2 = 0
  omega


/-- A dual hyperplane missing the odd frequencies contains zero or at
least four doubles, by the amplitude-eight slice mass bound. -/
theorem folded_outer_cut {n k} {f : Cube n → Int} (flat : Flat64 n f)
    (values : ∀ t, signedOrZero (f t) ∨ doubled (f t)) (proj : Cube n → Cube k)
    (linear : ∀ t w, proj (vxor n t w) = vxor k (proj t) (proj w))
    (single : ∀ t, f t % 2 = 1 → proj t = origin k) (y : Cube k) :
    let num := (foldDoubleSupport f).countP (fun p => decide (character k (proj p) y = -1))
    num = 0 ∨ 4 ≤ num := by
  dsimp only
  let test := fun p => decide (character k (proj p) y = -1)
  let entry := fun (t : Cube n) => if test t && decide (f t = 2 ∨ f t = -2) then (1:Int) else 0
  obtain ⟨x,hx⟩ := pull_character proj linear y
  have wt (t) : max (slice n f x (-1) t) (-(slice n f x (-1) t)) = 2 * entry t := by
    by_cases h : character k (proj t) y = -1
    · have no : f t % 2 ≠ 1 := by
        intro e; rw [single t e,char_zero] at h; contradiction
      rcases values t with (e|e|e)|(e|e) <;> simp [e] at no <;> simp [slice,hx,h,entry,test,e] <;> decide
    · simp [slice,hx,h,entry,test]
  have massEq : mass n (slice n f x (-1)) = 2 * ((foldDoubleSupport f).countP test : Int) := by
    unfold mass
    rw [funext wt,total_mul,double_count]
  by_cases small : (foldDoubleSupport f).countP test < 4
  · left
    have no := small_slice_zero n f (fun v => signs_of_square _ (flat v)) x (-1) (.inr rfl)
      (by rw [massEq]; omega)
    have z : mass n (slice n f x (-1)) = 0 := by
      unfold mass
      simp [no,total_zero]
    change (foldDoubleSupport f).countP test = 0
    omega
  · right; exact Nat.le_of_not_lt small

/-- For a nonempty odd support, a projected rank r>0 in the quotient
by its linear span consumes at least 2r+2 doubled points. -/
theorem folded_outer_rank {n k} {f : Cube n → Int} (flat : Flat64 n f)
    (values : ∀ t, signedOrZero (f t) ∨ doubled (f t)) (proj : Cube n → Cube k)
    (linear : ∀ t w, proj (vxor n t w) = vxor k (proj t) (proj w))
    (single : ∀ t, f t % 2 = 1 → proj t = origin k) (odd : ∃ t, f t % 2 = 1) :
    rank ((foldDoubleSupport f).map proj) = 0 ∨
    2 * rank ((foldDoubleSupport f).map proj) + 2 ≤ (foldDoubleSupport f).length :=
  paired_rank_bound proj _ (folded_outer_even flat values proj linear single odd)
    (fun y => by have := folded_outer_cut flat values proj linear single y; dsimp only at this; omega)

/-- Both the six- and seven-double branches have outside rank at most
two; in particular this is the required geometric estimate at t=14. -/
theorem seven_doubles_rank {n k} {f : Cube n → Int} (flat : Flat64 n f)
    (values : ∀ t, signedOrZero (f t) ∨ doubled (f t)) (proj : Cube n → Cube k)
    (linear : ∀ t w, proj (vxor n t w) = vxor k (proj t) (proj w))
    (single : ∀ t, f t % 2 = 1 → proj t = origin k) (odd : ∃ t, f t % 2 = 1)
    (few : (foldDoubleSupport f).length ≤ 7) : rank ((foldDoubleSupport f).map proj) ≤ 2 := by
  have h := folded_outer_rank flat values proj linear single odd
  omega


/-- Put a row in the affine slice consisting of points (1,t). -/
def liftRow {n} (f : Cube n → Int) : Cube (n+1) → Int
  | (true,t) => f t
  | (false,_) => 0

theorem liftRow_flat {n} {f : Cube n → Int} (flat : Flat64 n f) : Flat64 (n+1) (liftRow f) := by
  rintro ⟨b,t⟩; cases b <;> simpa [walsh,liftRow,walsh_zero,Int.neg_mul,Int.mul_neg] using flat t

theorem liftRow_doubles {n} (f : Cube n → Int) :
    foldDoubleSupport (liftRow f) = (foldDoubleSupport f).map lift := by
  unfold foldDoubleSupport
  have empty (xs : List (Cube n)) : xs.filter (fun _ => false) = [] := by induction xs <;> simp_all
  simp [cubeList,List.filter_map,liftRow,lift,Function.comp_def,empty]

/-- The outer rank is measured after lifting an affine set homogeneously
and killing the entire homogeneous span of the common odd frequencies. -/
noncomputable def outerRank {n} (E P : List (Cube n)) :=
  rank ((P.map lift).map (SpanQuotient.proj (E.map lift)))

theorem row_outer_budget {n} {f : Cube n → Int} (flat : Flat64 n f)
    (values : ∀ t, signedOrZero (f t) ∨ doubled (f t)) (odd : ∃ t, f t % 2 = 1) :
    outerRank (foldOddSupport f) (foldDoubleSupport f) = 0 ∨
    2 * outerRank (foldOddSupport f) (foldDoubleSupport f) + 2 ≤ (foldDoubleSupport f).length := by
  let U := (foldOddSupport f).map lift
  have val : ∀ t, signedOrZero (liftRow f t) ∨ doubled (liftRow f t) := by
    rintro ⟨b,t⟩; cases b
    · exact .inl (.inl rfl)
    · exact values t
  have ones (v) (h : liftRow f v % 2 = 1) : SpanQuotient.proj U v = origin _ := by
    apply (SpanQuotient.kernel U v).2
    obtain ⟨b,t⟩ := v; cases b
    · simp [liftRow] at h
    · exact .point (List.mem_map.mpr ⟨t,(mem_foldOddSupport f t).2 h,rfl⟩)
  obtain ⟨w,hw⟩ := odd
  have e := folded_outer_rank (liftRow_flat flat) val (SpanQuotient.proj U) (SpanQuotient.linear U)
    ones ⟨(true,w),hw⟩
  simpa only [liftRow_doubles,List.length_map,outerRank,U] using e

/-- Rank budget for the two actual folds around any specified direction. -/
theorem joint_rank_bound {n t f} (rows : CapTen.DirectionRows n t f)
    (odd : ∃ w, f false w % 2 = 1) :
    n+1 ≤ hRank (foldOddSupport (f false)) +
      outerRank (foldOddSupport (f false)) (foldDoubleSupport (f false)) +
      outerRank (foldOddSupport (f false)) (foldDoubleSupport (f true)) := by
  let E := foldOddSupport (f false)
  let P := foldDoubleSupport (f false)
  let Q := foldDoubleSupport (f true)
  let s := (P++Q)++E
  obtain ⟨w,hw⟩ := odd
  have wmem : w ∈ E := (mem_foldOddSupport _ w).2 hw
  have nonempty : s ≠ [] := by
    intro h; have hmem : w ∈ s := List.mem_append_right _ wmem
    rw [h] at hmem; contradiction
  have bound := full_hRank s nonempty (fun y k hy => rows.full y k (fun v hv => by
    apply hy
    have ow (b) (h : f b v % 2 = 1) : v ∈ E :=
      (mem_foldOddSupport _ _).2 ((rows.common b v) ▸ h)
    rcases hv with h|h
    · rcases rows.values false v with (e|e|e)|e
      · contradiction
      · exact List.mem_append_right _ (ow false (by rw [e]; decide))
      · exact List.mem_append_right _ (ow false (by rw [e]; decide))
      · exact List.mem_append_left _ (List.mem_append_left _ ((mem_foldDoubleSupport _ _).2 e))
    · rcases rows.values true v with (e|e|e)|e
      · contradiction
      · exact List.mem_append_right _ (ow true (by rw [e]; decide))
      · exact List.mem_append_right _ (ow true (by rw [e]; decide))
      · exact List.mem_append_left _ (List.mem_append_right _ ((mem_foldDoubleSupport _ _).2 e))))
  let U := E.map lift
  let a := P.map lift
  let b := Q.map lift
  have quot := SpanQuotient.rank_bound U (a++b)
  rw [List.map_append] at quot
  let pr := SpanQuotient.proj U
  have sub := rank_union (a.map pr) (b.map pr) [] (by simp) (by simp)
  change n+1 ≤ rank U + rank (a.map pr) + rank (b.map pr)
  change n+1 ≤ rank (s.map lift) at bound
  simp only [s,List.map_append] at bound
  change n+1 ≤ rank ((a++b)++U) at bound
  change rank ((a++b)++U) ≤ rank U + rank (a.map pr ++ b.map pr) at quot
  omega


/-- Pure finite-geometry catalogue statement about binary indicators.
The rank here is homogeneous, one above the affine dimension. -/
def CubicRankBound (weight : Int) (bound : Nat) : Prop :=
  ∀ s : Cube 14 → Int, (∀ t, s t = 0 ∨ s t = 1) →
    (∀ m ∈ Terminal.monomials 14 3, total 14 (fun t => s t * monomial 14 m t) % 2 = 0) →
    total 14 s = weight → hRank (foldOddSupport s) ≤ bound

theorem doubles_length {n} (f : Cube n → Int) :
    ((foldDoubleSupport f).length : Int) = countMag n 2 f := by
  have e := double_count f (fun _ => true)
  simpa [countMag,atMag] using e

theorem common_odd_list {n t f} (rows : CapTen.DirectionRows n t f) (b : Bool) :
    foldOddSupport (f b) = foldOddSupport (f false) := by
  unfold foldOddSupport
  simp only [rows.common b]

theorem odd_of_weight {n t f} (rows : CapTen.DirectionRows n t f) (pos : 0 < 64-2*t) :
    ∃ w, f false w % 2 = 1 := by
  apply Classical.byContradiction; intro no
  have z : (fun w => f false w % 2) = fun _ => 0 := by
    funext w
    have bad : f false w % 2 ≠ 1 := fun e => no ⟨w,e⟩
    omega
  have cnt := rows.weight
  rw [z,total_zero] at cnt
  omega

/-- Combine only a cubic-moment catalogue rank bound with the intrinsic
two-fold geometry. This statement quantifies over the original direction. -/
theorem direction_ne_of_rank {t : Int} {m r : Nat} (cat : CubicRankBound (64-2*t) m)
    (pos : 0 < 64-2*t) (small : t < 4*(r:Int)+8) (gap : m+2*r < 15)
    (a : Cube 15 → Int) (ha : CubeWitness 15 a) (d : Cube 15) (hd : d ≠ origin 15) :
    pairSum 15 (fun v => atMag 1 (a v)) d ≠ t := by
  intro eq
  obtain ⟨f,rows⟩ := CapTen.direction_rows (n:=14) a ha d hd t eq
  have odd := odd_of_weight rows pos
  have each (b : Bool) :
      outerRank (foldOddSupport (f false)) (foldDoubleSupport (f b)) ≤ r := by
    obtain ⟨w,hw⟩ := odd
    have bud := row_outer_budget (rows.flat b) (rows.values b)
      ⟨w,by rw [rows.common]; exact hw⟩
    rw [common_odd_list rows b] at bud
    have dbl := rows.doubles b
    rw [←doubles_length] at dbl
    omega
  let s := fun t => f false t % 2
  have one (x) : s x = 0 ∨ s x = 1 := by dsimp [s]; omega
  have bound := cat s one (CapTen.flat_odd_moments14 _ (rows.flat false)) rows.weight
  have same : foldOddSupport s = foldOddSupport (f false) := by simp [foldOddSupport,s]
  rw [same] at bound
  have geom := joint_rank_bound rows odd
  have h0 := each false
  have h1 := each true
  omega

/-- The weight-36 cubic-moment rank catalogue gives the fourteen-pair
direction exclusion (catalogue affine rank bound nine). -/
theorem direction_ne_fourteen (cat : CubicRankBound 36 10)
    (a : Cube 15 → Int) (ha : CubeWitness 15 a) (d : Cube 15) (hd : d ≠ origin 15) :
    pairSum 15 (fun v => atMag 1 (a v)) d ≠ 14 :=
  direction_ne_of_rank (r:=2) cat (by decide) (by decide) (by decide) a ha d hd

/-- The weight-28 cubic-moment rank catalogue gives the eighteen-pair
direction exclusion (catalogue affine rank bound seven). -/
theorem direction_ne_eighteen (cat : CubicRankBound 28 8)
    (a : Cube 15 → Int) (ha : CubeWitness 15 a) (d : Cube 15) (hd : d ≠ origin 15) :
    pairSum 15 (fun v => atMag 1 (a v)) d ≠ 18 :=
  direction_ne_of_rank (r:=3) cat (by decide) (by decide) (by decide) a ha d hd


private def tag {k} (x y z t : Cube k) :=
  (decide (character k t x = -1), decide (character k t y = -1), decide (character k t z = -1))

private theorem circuit_tags {k} (a b c d : Cube k) (rk : 3 ≤ rank [a,b,c,d])
    (cut : ∀ y, [a,b,c,d].countP (fun p => decide (character k p y = -1)) ≠ 1) :
    ∃ x y z, tag x y z a = (false,false,true) ∧ tag x y z b = (false,true,false) ∧
      tag x y z c = (true,false,false) ∧ tag x y z d = (true,true,true) := by
  classical
  have inside : InSpan [a,b,c] d := by
    apply Classical.byContradiction
    intro h
    obtain ⟨v,hv,neg⟩ := separating [a,b,c] d h
    have u := cut v
    simp [List.countP_cons,neg,hv a (by simp),hv b (by simp),hv c (by simp)] at u
  have triple : 3 ≤ rank [a,b,c] := by
    apply Nat.le_trans rk
    apply rank_mono
    intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl
    · exact .point (by simp)
    · exact .point (by simp)
    · exact .point (by simp)
    · exact inside
  have isolated (p q r : Cube k) (arr : ∀ t ∈ [a,b,c], t ∈ [p,q,r]) :
      ∃ v, character k p v = -1 ∧ character k q v = 1 ∧ character k r v = 1 := by
    have gt := Nat.le_trans triple (rank_mono (fun t ht => InSpan.point (arr t ht)))
    have out : ¬ InSpan [q,r] p := by
      intro hh
      rw [rank_cons,if_pos hh] at gt
      have sm := rank_length [q,r]; change _ ≤ 2 at sm; omega
    obtain ⟨v,on,off⟩ := separating [q,r] p out
    exact ⟨v,off,on q (by simp),on r (by simp)⟩
  have permuted (p q r : Cube k) (ha : a∈[p,q,r]) (hb : b∈[p,q,r]) (hc : c∈[p,q,r]) :
      ∀ t ∈ [a,b,c], t∈[p,q,r] := by
    intro t h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> assumption
  obtain ⟨x,cx,ax,bx⟩ := isolated c a b (permuted _ _ _ (by simp) (by simp) (by simp))
  obtain ⟨y,by',ay,cy⟩ := isolated b a c (permuted _ _ _ (by simp) (by simp) (by simp))
  obtain ⟨z,az,bz,cz⟩ := isolated a b c (fun _ h => h)
  have dx : character k d x = -1 := (character_sign k d x).resolve_left (fun off =>
    cut x (by simp [List.countP_cons,cx,ax,bx,off]))
  have dy : character k d y = -1 := (character_sign k d y).resolve_left (fun off =>
    cut y (by simp [List.countP_cons,by',ay,cy,off]))
  have dz : character k d z = -1 := (character_sign k d z).resolve_left (fun off =>
    cut z (by simp [List.countP_cons,az,bz,cz,off]))
  exact ⟨x,y,z,by simp [tag,ax,ay,az],by simp [tag,bx,by',bz],
    by simp [tag,cx,cy,cz],by simp [tag,dx,dy,dz]⟩

/-- With eight physical endpoints and projected rank at least three,
three quotient characters label them as two copies of each of the four
points of an affine plane missing zero. -/
theorem four_pair_tags {α : Type} {k} (proj : α → Cube k) (xs : List α) (len : xs.length = 8)
    (even : ∀ z, z ≠ origin k → xs.countP (fun p => decide (proj p = z)) % 2 = 0)
    (cut : ∀ y, xs.countP (fun p => decide (character k (proj p) y = -1)) ≠ 2)
    (rk : 3 ≤ rank (xs.map proj)) :
    ∃ x y z : Cube k, (xs.map (fun p => (decide (character k (proj p) x = -1),
      decide (character k (proj p) y = -1),decide (character k (proj p) z = -1)))).Perm
      [(false,false,true),(false,false,true),(false,true,false),(false,true,false),
       (true,false,false),(true,false,false),(true,true,true),(true,true,true)] := by
  obtain ⟨inside,pairs,perm,hin,hpair⟩ := pair_outer_fibers proj xs even
  obtain ⟨le,cf,sz⟩ := pairing_stats proj xs inside pairs perm hin hpair cut
  have lo := cut_rank _ cf
  simp only [List.length_map] at sz lo
  have num : pairs.length = 4 := by omega
  have inz : inside.length = 0 := by omega
  have en := List.length_eq_zero_iff.mp inz
  subst inside
  obtain ⟨a,b,c,d,rfl⟩ : ∃ a b c d, pairs = [a,b,c,d] := by
    cases pairs with
    | nil => simp at num
    | cons a pairs =>
      cases pairs with
      | nil => simp at num
      | cons b pairs =>
        cases pairs with
        | nil => simp at num
        | cons c pairs =>
          cases pairs with
          | nil => simp at num
          | cons d tail =>
            simp only [List.length_cons] at num
            have : tail = [] := List.length_eq_zero_iff.mp (by omega)
            exact ⟨_,_,_,_,by rw [this]⟩
  obtain ⟨x,y,z,ha,hb,hc,hd⟩ := circuit_tags _ _ _ _ (Nat.le_trans rk le) cf
  let key := fun p => tag x y z (proj p)
  refine ⟨x,y,z,?_⟩
  change (xs.map key).Perm _
  have mapped := perm.map key
  have ea := (hpair a (by simp)).1
  have eb := (hpair b (by simp)).1
  have ec := (hpair c (by simp)).1
  have ed := (hpair d (by simp)).1
  simpa only [List.nil_append,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.map_cons,
    List.map_nil,key,←ea,←eb,←ec,←ed,ha,hb,hc,hd] using mapped

end Walsh64.CapMiddle
