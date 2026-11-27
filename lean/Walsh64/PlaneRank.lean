import Walsh64.FourOutsidePlane
import Walsh64.PlaneFold

namespace Walsh64.PlaneRank

/-- Linear combinations over the binary field of points in a finite list. -/
inductive InSpan {n} (xs : List (Cube n)) : Cube n → Prop
  | zero : InSpan xs (origin n)
  | point {v} : v ∈ xs → InSpan xs v
  | add {u v} : InSpan xs u → InSpan xs v → InSpan xs (vxor n u v)

private theorem comm (n) (a b : Cube n) : vxor n a b = vxor n b a := by
  induction n with
  | zero => rfl
  | succ n ih => obtain ⟨a,u⟩ := a; obtain ⟨b,v⟩ := b; simp [vxor,Bool.xor_comm,ih u v]

private theorem assoc (n) (a b c : Cube n) : vxor n (vxor n a b) c = vxor n a (vxor n b c) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a,u⟩ := a; obtain ⟨b,v⟩ := b; obtain ⟨c,w⟩ := c
    simp [vxor,Bool.xor_assoc,ih u v w]

private theorem xor_zero (n) (a : Cube n) : vxor n a (origin n) = a := by
  induction n with
  | zero => cases a; rfl
  | succ n ih => obtain ⟨a,v⟩ := a; simp [vxor,origin,ih]

theorem span_of {n} {xs ys : List (Cube n)} (h : ∀ v ∈ xs, InSpan ys v)
    {v} (own : InSpan xs v) : InSpan ys v := by
  induction own with
  | zero => exact .zero
  | point hm => exact h _ hm
  | add _ _ ih jh => exact .add ih jh

private theorem embed_tail {n} (p : Cube n) {xs v} (h : InSpan xs v) : InSpan (p::xs) v :=
  span_of (fun x hx => .point (by simp [hx])) h

theorem split_span {n} {p : Cube n} {xs v} (h : InSpan (p::xs) v) :
    InSpan xs v ∨ InSpan xs (vxor n p v) := by
  induction h with
  | zero => exact .inl .zero
  | @point v hv =>
    rcases List.mem_cons.mp hv with rfl|h
    · exact .inr ((xor_origin_iff n _ _).mpr rfl ▸ InSpan.zero)
    · exact .inl (.point h)
  | @add a b _ _ ih jh =>
    rcases ih with ha|ha <;> rcases jh with hb|hb
    · exact .inl (.add ha hb)
    · right; rw [comm n a b,← assoc]; exact .add hb ha
    · right; rw [← assoc]; exact .add ha hb
    · left
      have he : vxor n (vxor n p a) (vxor n p b) = vxor n a b := by
        rw [comm n p a,assoc,xor_twice]
      exact he ▸ InSpan.add ha hb

noncomputable def rank {n} : List (Cube n) → Nat := by
  classical
  exact fun xs => xs.rec 0 (fun p ps r => r + if InSpan ps p then 0 else 1)

theorem rank_cons {n} (p : Cube n) (xs : List (Cube n)) :
    rank (p::xs) = rank xs + @ite _ (InSpan xs p) (Classical.propDecidable _) 0 1 := rfl

noncomputable def elements {n} : List (Cube n) → List (Cube n) := by
  classical
  exact fun xs => xs.rec [origin n] (fun p ps es => if InSpan ps p then es else es ++ es.map (vxor n p))

theorem mem_elements {n} (xs : List (Cube n)) (v : Cube n) :
    v ∈ elements xs ↔ InSpan xs v := by
  classical
  induction xs generalizing v with
  | nil =>
    change v ∈ [origin n] ↔ _
    constructor
    · intro h; have eq : v = origin n := by simpa using h
      exact eq ▸ InSpan.zero
    · intro h
      suffices eq : v = origin n by simp [eq]
      induction h with
      | zero => rfl
      | point hm => contradiction
      | add _ _ ha hb => rw [ha,hb,xor_zero]
  | cons p ps ih =>
    change v ∈ (if InSpan ps p then elements ps else elements ps ++ (elements ps).map (vxor n p)) ↔ _
    by_cases hp : InSpan ps p
    · rw [if_pos hp,ih]
      exact ⟨embed_tail p,span_of (fun t ht => by
        rcases List.mem_cons.mp ht with rfl|hm; exact hp; exact .point hm)⟩
    · rw [if_neg hp,List.mem_append,List.mem_map]
      constructor
      · rintro (h|⟨u,hu,rfl⟩)
        · exact embed_tail p ((ih _).mp h)
        · exact .add (.point (by simp)) (embed_tail p ((ih _).mp hu))
      · intro h
        rcases split_span h with hv|hv
        · exact .inl ((ih _).mpr hv)
        · exact .inr ⟨_,(ih _).mpr hv,xor_twice n p v⟩

private theorem nodup_map {α β : Type} {xs : List α} (h : xs.Nodup) (f : α → β)
    (inj : ∀ x y, f x = f y → x=y) : (xs.map f).Nodup :=
  by
    induction xs with
    | nil => simp
    | cons p xs ih =>
      obtain ⟨hp,hn⟩ := List.nodup_cons.mp h
      apply List.nodup_cons.mpr
      refine ⟨?_,ih hn⟩
      intro hm
      obtain ⟨q,hq,eq⟩ := List.mem_map.mp hm
      exact hp (inj q p eq ▸ hq)

theorem elements_nodup {n} (xs : List (Cube n)) : (elements xs).Nodup := by
  classical
  induction xs with
  | nil => change [origin n].Nodup; simp
  | cons p ps ih =>
    change (if InSpan ps p then elements ps else elements ps ++ (elements ps).map (vxor n p)).Nodup
    split
    · exact ih
    · rename_i absent
      apply List.pairwise_append.mpr
      refine ⟨ih,nodup_map ih (vxor n p) (fun u v he => by
        simpa only [xor_twice] using congrArg (vxor n p) he),?_⟩
      intro x hx y hy eq
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
      have h := InSpan.add ((mem_elements ps x).mp hx) ((mem_elements ps v).mp hv)
      rw [eq,comm n (vxor n p v),xor_sandwich] at h
      exact absent h

theorem elements_length {n} (xs : List (Cube n)) : (elements xs).length = 2^rank xs := by
  classical
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    change (if InSpan ps p then elements ps else elements ps ++ (elements ps).map (vxor n p)).length = _
    rw [rank_cons]; by_cases h : InSpan ps p <;> simp [h,ih,Nat.pow_succ,Nat.mul_two]

theorem rank_mono {n} {xs ys : List (Cube n)} (incl : ∀ t ∈ xs, InSpan ys t) : rank xs ≤ rank ys := by
  have h := length_bound (elements xs) (elements ys) (elements_nodup xs) (fun t ht =>
    (mem_elements ys t).mpr (span_of incl ((mem_elements xs t).mp ht)))
  rw [elements_length,elements_length] at h
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp h

private theorem diminishing {n} (add xs ys : List (Cube n)) (inc : ∀ t ∈ xs, InSpan ys t) :
    rank (add++ys) + rank xs ≤ rank (add++xs) + rank ys := by
  classical
  induction add with
  | nil => simp [Nat.add_comm]
  | cons p ps ih =>
    simp only [List.cons_append,rank_cons]
    by_cases h : InSpan (ps++xs) p
    · have k : InSpan (ps++ys) p := span_of (fun t ht => by
        rcases List.mem_append.mp ht with a|a
        · exact .point (List.mem_append_left _ a)
        · exact span_of (fun u hu => .point (List.mem_append_right _ hu)) (inc t a)) h
      simp [h,k,ih]
    · rw [if_neg h]; split <;> omega

theorem rank_union {n} (a b common : List (Cube n))
    (ha : ∀ t ∈ common, InSpan a t) (hb : ∀ t ∈ common, InSpan b t) :
    rank (a++b) + rank common ≤ rank a + rank b := by
  have sub := diminishing a common b hb
  have le : rank (a++common) ≤ rank a := rank_mono fun t ht => by
    rcases List.mem_append.mp ht with h|h; exact .point h; exact ha t h
  omega

def lift {n} (t : Cube n) : Cube (n+1) := (true,t)

/-- The dimension of the affine evaluation code. For a nonempty set it
equals one plus the affine dimension of the set of points. -/
noncomputable def hRank {n} (xs : List (Cube n)) : Nat := rank (xs.map lift)

theorem hRank_mono {n} {xs ys : List (Cube n)} (h : ∀ p ∈ xs, p ∈ ys) : hRank xs ≤ hRank ys :=
  rank_mono fun _ ht => by
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
    exact .point (List.mem_map.mpr ⟨p,h _ hp,rfl⟩)

theorem hRank_union {n} (a b common : List (Cube n))
    (ha : ∀ t ∈ common, t ∈ a) (hb : ∀ t ∈ common, t ∈ b) :
    hRank (a++b) + hRank common ≤ hRank a + hRank b := by
  unfold hRank; rw [List.map_append]
  apply rank_union <;> intro t ht <;> obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
  · exact .point (List.mem_map.mpr ⟨p,ha _ hp,rfl⟩)
  · exact .point (List.mem_map.mpr ⟨p,hb _ hp,rfl⟩)

theorem hRank_adjoin {n} (xs ys : List (Cube n)) : hRank (xs++ys) ≤ xs.length + hRank ys := by
  classical
  induction xs with
  | nil => simp
  | cons x xs ih =>
    change rank (lift x :: (xs++ys).map lift) ≤ _ + _
    rw [rank_cons]; change _ ≤ (xs.length+1)+hRank ys
    change rank ((xs++ys).map lift) ≤ xs.length+hRank ys at ih
    split <;> omega

/-- The homogeneous span contains the listed points with leading bit one
and the disjoint translate with leading bit zero. -/
theorem twice_length_le_pow {n} (xs : List (Cube n)) (hd : xs.Nodup) :
    2 * xs.length ≤ 2^hRank xs := by
  cases xs with
  | nil => simp
  | cons p ps =>
    let xs := p::ps
    let base := xs.map lift
    let translate := vxor (n+1) (lift p)
    have nb : base.Nodup := nodup_map hd lift (fun _ _ h => congrArg Prod.snd h)
    have nt : (base.map translate).Nodup := nodup_map nb translate (fun u v h => by
      simpa only [translate,xor_twice] using congrArg translate h)
    have nz : (base ++ base.map translate).Nodup := by
      apply List.pairwise_append.mpr
      refine ⟨nb,nt,?_⟩
      intro x hx y hy eq
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp hz
      exact Bool.noConfusion (congrArg Prod.fst eq)
    have here : lift p ∈ base := by simp [base,xs]
    have l := length_bound (base++base.map translate) (elements base) nz (fun t ht => by
      apply (mem_elements _ _).mpr
      rcases List.mem_append.mp ht with hx|hx
      · exact .point hx
      · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx; exact .add (.point here) (.point hz))
    rw [elements_length] at l
    simp only [List.length_append,List.length_map] at l
    simpa only [hRank,base,xs,List.length_map,Nat.two_mul] using l

private theorem char_add (n) (p q y : Cube n) :
    character n (vxor n p q) y = character n p y * character n q y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a,p⟩ := p; obtain ⟨b,q⟩ := q; obtain ⟨c,y⟩ := y
    cases a <;> cases b <;> cases c <;> simp [vxor, character, ih, Int.neg_mul, Int.mul_neg]

theorem char_zero (n) (y : Cube n) : character n (origin n) y = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => obtain ⟨b,t⟩ := y; simp [character,origin,ih]

theorem char_on_span {n} {xs : List (Cube n)} {y} (on : ∀ t ∈ xs, character n t y = 1) {t}
    (hm : InSpan xs t) : character n t y = 1 := by
  induction hm with
  | zero => exact char_zero n _
  | point h => exact on _ h
  | add _ _ ih jh => simp [char_add,ih,jh]

/-- A point outside a generated binary subspace can be separated by a
character, by correcting a separating character on each added generator. -/
theorem separating {n} (xs : List (Cube n)) (v) (absent : ¬ InSpan xs v) :
    ∃ y, (∀ t ∈ xs, character n t y = 1) ∧ character n v y = -1 := by
  induction xs generalizing v with
  | nil =>
    have nz : v ≠ origin n := fun e => absent (e ▸ InSpan.zero)
    obtain ⟨y,hy⟩ := separates n v (origin n) nz
    rw [char_zero] at hy
    exact ⟨y, by simp, (character_sign n v y).resolve_left hy⟩
  | cons p ps ih =>
    obtain ⟨a,ha,va⟩ := ih v (fun e => absent (embed_tail _ e))
    by_cases pa : character n p a = 1
    · exact ⟨a,fun t ht => (List.mem_cons.mp ht).elim (fun e => e ▸ pa) (ha t),va⟩
    have ap := (character_sign n p a).resolve_left pa
    have npv : ¬ InSpan ps (vxor n p v) := by
      intro h
      have h' : InSpan (p::ps) (vxor n p (vxor n p v)) :=
        .add (.point (by simp)) (embed_tail _ h)
      exact absent (xor_twice n p v ▸ h')
    obtain ⟨b,hb,vb⟩ := ih (vxor n p v) npv
    rw [char_add] at vb
    rcases character_sign n p b with pb|pb
    · rw [pb,Int.one_mul] at vb
      exact ⟨b,fun t ht => (List.mem_cons.mp ht).elim (fun e => e ▸ pb) (hb t),vb⟩
    · have val : character n v b = 1 := by rw [pb] at vb; omega
      refine ⟨vxor n a b,?_,?_⟩
      · intro t ht; rw [character_xor]
        rcases List.mem_cons.mp ht with rfl|h
        · rw [ap,pb]; decide
        · simp [ha t h,hb t h]
      · simp [character_xor,va,val]

private theorem cube_card (n) : (cubeList n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [cubeList,ih,Nat.pow_succ,Nat.mul_two]

/-- When the nonempty support has no nonzero constant affine normal,
its homogeneous rank is at least the ambient dimension plus one. -/
theorem full_hRank {n} (xs : List (Cube n)) (nonempty : xs ≠ [])
    (full : ∀ y k, (∀ t ∈ xs, character n t y = k) → y = origin n) :
    n+1 ≤ hRank xs := by
  classical
  let cols := xs.map lift
  have all (v : Cube (n+1)) : InSpan cols v := by
    apply Classical.byContradiction; intro outside
    obtain ⟨⟨b,y⟩,on,off⟩ := separating cols v outside
    have cu (t) (h : t ∈ xs) : character (n+1) (lift t) (b,y) = 1 :=
      on _ (List.mem_map.mpr ⟨t,h,rfl⟩)
    cases b
    · have eq := full y 1 (fun t h => by simpa [lift,character] using cu t h)
      subst y; change character (n+1) v (origin (n+1)) = -1 at off
      rw [char_at_origin] at off; contradiction
    · have eq := full y (-1) (fun t h => by have k := cu t h; simp [lift,character] at k; omega)
      subst y
      obtain ⟨t,ht⟩ := List.exists_mem_of_ne_nil xs nonempty
      have k := cu t ht
      simp [lift,character,char_at_origin] at k
  have l := length_bound (cubeList (n+1)) (elements cols) (cube_nodup _) (fun v _ => (mem_elements _ _).mpr (all v))
  rw [cube_card,elements_length] at l
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp l

/-- The overlap estimate in homogeneous ranks, including empty overlap.
There is no need to classify the possible weights of the three rows. -/
theorem three_set_bound {n} (b c overlap extra target : List (Cube n)) (dB dC : Nat)
    (sharedB : ∀ t ∈ overlap, t ∈ b) (sharedC : ∀ t ∈ overlap, t ∈ c)
    (nd : overlap.Nodup) (covers : ∀ t ∈ target, t ∈ extra++(b++c))
    (rb : hRank b + dB ≤ 7) (rc : hRank c + dC ≤ 7)
    (small : extra.length ≤ dB + dC)
    (balance : overlap.length + 2*(dB+dC) = 8+2*extra.length) :
    hRank target ≤ 10 := by
  have sub := hRank_union b c overlap sharedB sharedC
  have extraCost := hRank_adjoin extra (b++c)
  have inc := hRank_mono covers
  have size := twice_length_le_pow overlap nd
  apply Classical.byContradiction; intro high
  have three : hRank overlap ≤ 3 := by omega
  have bound8 : 2^hRank overlap ≤ 8 := Nat.pow_le_pow_right (by decide) three
  have one : hRank overlap ≤ 1 := by omega
  have bound2 : 2^hRank overlap ≤ 2 := Nat.pow_le_pow_right (by decide) one
  omega

private theorem rows_bound_order {n inner g h j} (rows : PlaneFoldRows n inner g h j)
    (target : List (Cube n)) (cover : ∀ t ∈ target, g t ≠ 0 ∨ h t ≠ 0 ∨ j t ≠ 0)
    (bh : hRank (foldSupport h) + (foldDoubleSupport h).length ≤ 7)
    (bj : hRank (foldSupport j) + (foldDoubleSupport j).length ≤ 7)
    (small : (foldDoubleSupport g).length ≤ (foldDoubleSupport h).length + (foldDoubleSupport j).length) :
    hRank target ≤ 10 := by
  let ov := (foldOddSupport h).filter (fun t => decide (j t % 2 = 1))
  have common (t) (hm : t ∈ ov) : h t % 2 = 1 ∧ j t % 2 = 1 := by
    simpa [ov,mem_foldOddSupport] using hm
  apply three_set_bound (foldSupport h) (foldSupport j) ov (foldDoubleSupport g) target
    (foldDoubleSupport h).length (foldDoubleSupport j).length
  · intro t hm; rw [mem_foldSupport]; have v := (common t hm).1; omega
  · intro t hm; rw [mem_foldSupport]; have v := (common t hm).2; omega
  · exact ((cube_nodup n).filter _).filter _
  · intro t ht
    simp only [List.mem_append, mem_foldSupport,mem_foldDoubleSupport]
    rcases cover t ht with nonz|nonz|nonz
    · have v := rows.first.values t
      have par := rows.parity t
      rcases v with (v|v|v)|d
      · contradiction
      · rw [v] at par; omega
      · rw [v] at par; omega
      · exact .inl d
    · exact .inr (.inl nonz)
    · exact .inr (.inr nonz)
  · exact bh
  · exact bj
  · exact small
  · dsimp only [ov]; have e := rows.odd_overlap
    have g := rows.first.lengths; have h := rows.second.lengths; have j := rows.third.lengths
    omega

/-- Three actual folded spectra whose individual homogeneous ranks obey the
single-row bound have union of affine rank at most nine. -/
theorem folded_union_rank {n inner g h j} (rows : PlaneFoldRows n inner g h j)
    (bg : hRank (foldSupport g) + (foldDoubleSupport g).length ≤ 7)
    (bh : hRank (foldSupport h) + (foldDoubleSupport h).length ≤ 7)
    (bj : hRank (foldSupport j) + (foldDoubleSupport j).length ≤ 7) :
    hRank (foldSupport g ++ foldSupport h ++ foldSupport j) ≤ 10 := by
  have members (t) (ht : t ∈ foldSupport g ++ foldSupport h ++ foldSupport j) :
      g t ≠ 0 ∨ h t ≠ 0 ∨ j t ≠ 0 := by
    simp only [List.mem_append,mem_foldSupport] at ht
    simpa only [or_assoc] using ht
  by_cases small : (foldDoubleSupport g).length ≤ (foldDoubleSupport h).length + (foldDoubleSupport j).length
  · exact rows_bound_order rows _ members bh bj small
  · have swap : PlaneFoldRows n inner h g j :=
      ⟨rows.second,rows.first,rows.third,fun t => by
        have eq := rows.parity t; simpa only [Int.add_comm (h t % 2) (g t % 2)] using eq,
       fun t => by rw [rows.cover]; exact or_left_comm⟩
    exact rows_bound_order swap _ (fun t ht => (or_left_comm.mp (members t ht))) bg bj (by omega)

/-- The actual folded union contradicts a full inner spectrum on twelve or
more coordinates. Only the single-row homogeneous rank estimates are inputs. -/
theorem folded_not_full {n inner g h j} (rows : PlaneFoldRows n inner g h j) (large : 10 ≤ n)
    (bg : hRank (foldSupport g) + (foldDoubleSupport g).length ≤ 7)
    (bh : hRank (foldSupport h) + (foldDoubleSupport h).length ≤ 7)
    (bj : hRank (foldSupport j) + (foldDoubleSupport j).length ≤ 7) :
    ¬ FullAffine (n+2) inner := by
  intro full
  let xs := foldSupport g ++ foldSupport h ++ foldSupport j
  have len := rows.first.lengths
  have nonempty : xs ≠ [] := by
    intro z
    have lx : xs.length = 0 := by rw [z]; rfl
    simp only [xs,List.length_append] at lx
    omega
  have low := full_hRank xs nonempty (fun y k const => rows.union_full full y k (fun t ht => const t (by
    simp only [xs,List.mem_append,mem_foldSupport]
    simpa only [or_assoc] using ht)))
  have high := folded_union_rank rows bg bh bj
  change n+1 ≤ hRank (foldSupport g ++ foldSupport h ++ foldSupport j) at low
  omega

/-- A linear map cannot increase the column rank of a list. -/
theorem rank_image_le {n k} (F : Cube n → Cube k) (zero : F (origin n) = origin k)
    (linear : ∀ a b, F (vxor n a b) = vxor k (F a) (F b)) (xs : List (Cube n)) :
    rank (xs.map F) ≤ rank xs := by
  classical
  have carry (s : List (Cube n)) {t} (ht : InSpan s t) : InSpan (s.map F) (F t) := by
    induction ht with
    | zero => rw [zero]; exact .zero
    | point h => exact .point (List.mem_map.mpr ⟨_,h,rfl⟩)
    | add _ _ a b => rw [linear]; exact .add a b
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons p ps ih =>
    rw [List.map_cons,rank_cons,rank_cons]
    by_cases h : InSpan ps p
    · rw [if_pos h,if_pos (carry _ h)]; exact ih
    · rw [if_neg h]; split <;> omega

/-- A set contained in a translate of the span of U has homogeneous
rank at most one plus the ordinary rank of U. -/
theorem coset_hRank_le {n} (xs U : List (Cube n)) (p : Cube n)
    (cover : ∀ t ∈ xs, InSpan U (vxor n p t)) : hRank xs ≤ rank U + 1 := by
  let low (t : Cube n) : Cube (n+1) := (false,t)
  let sides := U.map low
  have incl {t} (ht : InSpan U t) : InSpan sides (low t) := by
    induction ht with
    | zero => exact .zero
    | point h => exact .point (List.mem_map.mpr ⟨_,h,rfl⟩)
    | add _ _ a b => exact .add a b
  have bound : hRank xs ≤ rank (lift p :: sides) := by
    apply rank_mono
    intro z hz
    obtain ⟨t,hm,rfl⟩ := List.mem_map.mp hz
    have h := InSpan.add (InSpan.point (List.mem_cons_self (a:=lift p) (l:=sides)))
      (embed_tail (lift p) (incl (cover t hm)))
    change @InSpan (n+1) (lift p::sides) (true,vxor n p (vxor n p t)) at h
    rwa [xor_twice] at h
  have le : rank sides ≤ rank U := rank_image_le low rfl (fun _ _ => rfl) U
  rw [rank_cons] at bound; split at bound <;> omega

end Walsh64.PlaneRank
