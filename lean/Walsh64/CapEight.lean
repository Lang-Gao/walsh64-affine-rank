import Walsh64.ExcludeRankTwelve
import Walsh64.CapEightCatalogue

namespace Walsh64.CapEight

private theorem sum_filter {α} (xs : List α) (pick : α → Bool) (g : α → Int) :
    (xs.map (fun t => if pick t then g t else 0)).sum = ((xs.filter pick).map g).sum := by
  induction xs with
  | nil => rfl
  | cons t xs ih => cases h : pick t <;> simp [List.filter,h,ih]

private theorem planeOfCut {n f} (rows : CapTen.FoldRows n 8 f) (b : Bool)
    (u : OddNormal (f false))
    (off : ∀ t, atMag 2 (f b t) = 1 → character n t u.axis ≠ u.sign) :
    ∃ p q r s : Cube n,
      (cubeList n).filter (fun t => decide (atMag 2 (f b t) = 1)) = [p,q,r,s] ∧
      [p,q,r,s].Nodup ∧ vxor n p q = vxor n r s := by
  let i := f b
  let pick := fun t => decide (atMag 2 (i t) = 1)
  let pts := (cubeList n).filter pick
  have counts := rows.doubles b
  have cardinal : countMag n 2 i = 4 := by change countMag n 2 (f b) = 4; omega
  have hf := count_flags_list n pick
  have eq (t) : (if pick t then (1:Int) else 0) = atMag 2 (i t) := by
    simp only [pick,atMag]; split <;> decide
  rw [show (fun t => if pick t then (1:Int) else 0) = _ from funext eq] at hf
  have size : pts.length = 4 := by
    change (total n (fun t => atMag 2 (i t))) = _ at hf
    unfold countMag at cardinal
    simp only [List.countP_eq_length_filter] at hf
    dsimp only [pts]; omega
  have four (xs : List (Cube n)) (len : xs.length = 4) : ∃ p q r s, xs = [p,q,r,s] := by
    match xs with
    | [p,q,r,s] => exact ⟨p,q,r,s,rfl⟩
    | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp at len
  obtain ⟨p,q,r,s,e⟩ := four pts size
  have val (t) (h : t ∈ [p,q,r,s]) : i t = 2 ∨ i t = -2 := by
    rw [← e] at h
    have m : pick t = true := (List.mem_filter.mp h).2
    simpa [pick,atMag] using m
  have both (z : Int) (hz : z=2 ∨ z= -2) : (z/2=1 ∨ z/2= -1) ∧ z = 2*(z/2) := by
    rcases hz with rfl|rfl <;> decide
  have hp := both _ (val p (by simp)); have hq := both _ (val q (by simp))
  have hr := both _ (val r (by simp)); have hs := both _ (val s (by simp))
  have side : -u.sign = 1 ∨ -u.sign = -1 := by have := u.isSign; omega
  have sideValue (t) : slice n i u.axis (-u.sign) t = if pick t then i t else 0 := by
    by_cases h : atMag 2 (i t) = 1
    · have out := off t h
      have sig := character_sign n t u.axis; have := u.isSign
      have eqc : character n t u.axis = -u.sign := by omega
      simp [slice,eqc,pick,h]
    · simp only [pick,h,decide_false,Bool.false_eq_true,↓reduceIte,slice]
      split
      · rename_i hit
        have even : i t % 2 = 0 := by
          apply Classical.byContradiction; intro odd
          have h' := u.constant t (by rw [← rows.common b t]; exact odd)
          have us := u.isSign
          omega
        rcases (show signedOrZero (i t) ∨ doubled (i t) from rows.values b t) with (z|z|z)|(z|z) <;> simp [atMag,z] at even h ⊢
      · rfl
  have div4 (y) : ((i p/2)*character n p y + (i q/2)*character n q y +
      (i r/2)*character n r y + (i s/2)*character n s y)%4 = 0 := by
    have h := slice_div_eight n i (rows.flat b) u.axis (-u.sign) side y
    rw [walsh_expansion] at h
    have entry (t) : slice n i u.axis (-u.sign) t * character n t y =
        (if pick t then i t * character n t y else 0) := by
      rw [sideValue]; cases pick t <;> simp
    rw [show (fun t => slice n i u.axis (-u.sign) t * character n t y) = _ from funext entry] at h
    rw [sum_filter] at h
    change (((pts.map (fun t => i t * character n t y)).sum)%8) = 0 at h
    rw [e] at h
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at h
    rw [hp.2,hq.2,hr.2,hs.2] at h
    simp only [Int.mul_assoc] at h
    omega
  refine ⟨p,q,r,s,e,?_,four_term_plane _ _ _ _ _ _ _ _ hp.1 hq.1 hr.1 hs.1 div4 |>.1⟩
  rw [← e]; exact (cube_nodup n).filter pick


private theorem existsOdd {n f} (rows : CapTen.FoldRows n 8 f) :
    ∃ t, f false t % 2 ≠ 0 := by
  apply Classical.byContradiction; intro h
  have eq : (fun v => f false v % 2) = (fun _ => 0) := by
    funext v; apply Classical.byContradiction; exact fun nz => h ⟨v,nz⟩
  have wt := rows.weight; rw [eq,total_zero] at wt; omega

private theorem existsDouble {n f} (rows : CapTen.FoldRows n 8 f) (b : Bool) :
    ∃ t, atMag 2 (f b t) = 1 := by
  apply Classical.byContradiction; intro h
  have eq : (fun v => atMag 2 (f b v)) = (fun _ => 0) := by
    funext v; unfold atMag; split
    · rename_i hit; exact (h ⟨v,if_pos hit⟩).elim
    · rfl
  have wt := rows.doubles b; unfold countMag at wt; rw [eq,total_zero] at wt; omega

private theorem onto {n} (c : Coordinates n) (p : Cube n) : ∃ t, c.position t = p := by
  obtain ⟨t,_,e⟩ := List.mem_map.mp (c.perm.symm.mem_iff.mp (cube_mem n p))
  exact ⟨t,e⟩

private theorem char_left (n) (p q y : Cube n) :
    character n (vxor n p q) y = character n p y * character n q y := by
  induction n with
  | zero => simp [character,vxor]
  | succ n ih =>
    obtain ⟨a,p⟩ := p; obtain ⟨b,q⟩ := q; obtain ⟨e,y⟩ := y
    cases a <;> cases b <;> cases e <;> simp [character,vxor,ih,Int.mul_neg,Int.neg_mul]

private theorem allDoublesOutside {n f} (rows : CapTen.FoldRows n 8 f) (b : Bool)
    (u : OddNormal (f false)) (nc : ¬∀ t, f b t ≠ 0 → character n t u.axis = u.sign)
    (v : Cube n) (hv : atMag 2 (f b v) = 1) : character n v u.axis ≠ u.sign := by
  intro inside
  let outside := fun t => if character n t u.axis = u.sign then 0 else atMag 2 (f b t)
  have low : 4 ≤ total n outside := CapTen.four_doubles_opposite rows b u nc
  have cmp : total n (fun t => outside t + indicatorAt v t) ≤ countMag n 2 (f b) := by
    apply total_mono; intro t
    by_cases ht : t = v
    · subst t; simp [outside,inside,indicatorAt,hv]
    · simp only [indicatorAt,if_neg ht,Int.add_zero,outside]
      split <;> unfold atMag <;> split <;> decide
  rw [total_add,indicator_total] at cmp
  have count := rows.doubles b; omega

private theorem transferSign (a k v : Int) (sg : a = 1 ∨ a = -1) (h : k = a*v) :
    v=a*k := by rcases sg with rfl|rfl <;> simp_all

private theorem tailCondition {n} (p t y : Cube n) (k : Int)
    (sk : k=1 ∨ k= -1) (a : Bool) (ht : character n t y = k)
    (he : character n (if a then vxor n p t else p) y = k) :
    (if a && decide (k= -1) then -character n p y else character n p y) = k := by
  have sp := character_sign n p y
  cases a <;> rcases sk with rfl|rfl <;> simp [char_left,ht] at he ⊢ <;> omega

/-- At least fourteen quotient dimensions force the common odd support of
an eight-pair fold to span the quotient. All four double coefficients of
any nonconstant branch lie on the opposite side of an odd normal. -/
theorem odd_full {n f} (rows : CapTen.FoldRows (n+3) 8 f) (large : 11 ≤ n) :
    FullAffine (n+3) (fun t => f false t % 2) := by
  intro u k constant
  by_cases hu : u = origin _
  · exact hu
  apply False.elim
  obtain ⟨t,ht⟩ := existsOdd rows
  have sign := character_sign _ t u; rw [constant t ht] at sign
  let normal : OddNormal (f false) := ⟨u,k,sign,constant⟩
  obtain ⟨b,nc⟩ : ∃ b, ¬∀ v, f b v ≠ 0 → character _ v normal.axis = normal.sign := by
    apply Classical.byContradiction; intro h
    apply hu; apply rows.full u k; intro v hv
    rcases hv with hv|hv
    · exact Classical.byContradiction (fun neq => h ⟨false,fun all => neq (all v hv)⟩)
    · exact Classical.byContradiction (fun neq => h ⟨true,fun all => neq (all v hv)⟩)
  have off := allDoublesOutside rows b normal nc
  obtain ⟨c,flat,single,outside,dual0,_⟩ := PlaneCoordinates.chart_four (rows.flat b)
    (rows.values b) (fun v => (rows.common b v).symm) ⟨t,ht⟩ normal hu off
    (planeOfCut rows b normal off)
  obtain ⟨z,ff,si,ex,_⟩ := PlaneCoordinates.normalizeSigns (fun v => f b (c.position v))
    flat single outside
  let g := fun v => f b (c.position v) * character (n+3) v z
  obtain ⟨h,j,l,r⟩ := plane_fold_of_normalized g ff si ex
  let xs := foldSupport h ++ foldSupport j ++ foldSupport l
  have member (v : Cube n) : v ∈ xs ↔ h v ≠ 0 ∨ j v ≠ 0 ∨ l v ≠ 0 := by
    simp [xs,mem_foldSupport,or_assoc]
  have upper : PlaneRank.hRank xs ≤ 10 := PlaneRank.folded_union_rank r
    (GaussianRow.folded_row_budget r.first) (GaussianRow.folded_row_budget r.second)
    (GaussianRow.folded_row_budget r.third)
  have nonempty : xs ≠ [] := by
    intro nil; have hn : xs.length=0 := by rw [nil]; rfl
    simp only [xs,List.length_append] at hn; have := r.first.lengths; omega
  obtain ⟨base,baseMem⟩ := List.exists_mem_of_ne_nil xs nonempty
  obtain ⟨p,hp⟩ := existsDouble rows (!b)
  obtain ⟨⟨tag,j₀,l₀,q⟩,ep⟩ := onto c p; subst p
  let extra := if tag then vxor n q base else q
  have budget := PlaneRank.hRank_adjoin [extra] xs
  have low : n+1 ≤ PlaneRank.hRank ([extra]++xs) := by
    apply PlaneRank.full_hRank _ (by simp)
    intro y k all
    have get (v : Cube n) (m : v ∈ xs) : character n v y = k := all v (by simp [m])
    have ord := character_sign n base y; rw [get base baseMem] at ord
    let x : Cube (n+3) := (decide (k = -1),false,false,y)
    have atQ : character (n+3) (tag,j₀,l₀,q) x = k := by
      have e := tailCondition q base y k ord tag (get base baseMem) (all extra (by simp))
      simpa [x,character] using e
    have firstIn (p : Cube (n+3)) (hn : f b (c.position p) ≠ 0) :
        character _ p x = k := by
      have nz : g p ≠ 0 := by
        rcases character_sign _ p z with he|he <;> simpa [g,he] using hn
      obtain ⟨d,j',l',v⟩ := p
      cases d
      · have cv := (r.cover v).mp ⟨j',l',nz⟩
        simpa [x,character] using get v ((member v).mpr cv)
      · have hv : v = origin n := by
          apply Classical.byContradiction; intro neq; apply nz
          simpa only [if_neg neq] using ex j' l' v
        subst v
        rcases ord with hk|hk <;> simp [x,character,hk,PlaneRank.char_zero]
    have transfer (p : Cube (n+3)) (e : character _ p x = k) :
        character _ (c.position p) (c.dual x) = c.phase x * k :=
      transferSign _ _ _ (c.isSign x) (e.symm.trans (c.law p x))
    have first (p) (non : f b p ≠ 0) : character _ p (c.dual x) = c.phase x*k := by
      obtain ⟨v,e⟩ := onto c p; subst p; exact transfer v (firstIn v non)
    let u' : OddNormal (f false) := {
      axis := c.dual x, sign := c.phase x*k,
      isSign := by rcases c.isSign x with a|a <;> rcases ord with hk|hk <;> simp [a,hk],
      constant := by
        intro v hv; apply first; intro z
        have eq := rows.common b v; rw [z] at eq; omega }
    have second : ∀ t, f (!b) t ≠ 0 → character _ t u'.axis = u'.sign := by
      apply Classical.byContradiction; intro nc'
      exact allDoublesOutside rows (!b) u' nc' _ hp (transfer _ atQ)
    have dz : c.dual x = origin _ := by
      apply rows.full (c.dual x) (c.phase x*k); intro t e
      cases b <;> rcases e with e|e
      · exact first t e
      · exact second t e
      · exact second t e
      · exact first t e
    exact congrArg (fun v : Cube (n+3) => v.2.2.2) (dual0 x dz)
  simp only [List.length_cons,List.length_nil] at budget
  omega

/-- The sole external input is the pure-set catalogue in the full-rank
48-point sector of the 14-dimensional quotient. -/
theorem direction_ne_eight (cat : CapEightCatalogue.Catalogue48)
    (a : Cube 15 → Int) (ha : CubeWitness 15 a) (d : Cube 15) (hd : d ≠ origin 15) :
    pairSum 15 (fun t => atMag 1 (a t)) d ≠ 8 := by
  intro eight
  obtain ⟨f,rows⟩ := CapTen.rows_of_direction (n:=14) a ha d hd 8 eight (by decide)
  exact CapEightCatalogue.excludes cat (rows.flat false) rows.weight (odd_full (n:=11) rows (by decide))

end Walsh64.CapEight
