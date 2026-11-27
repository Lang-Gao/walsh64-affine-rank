import Walsh64.FourOutsidePlane

namespace Walsh64.CapTwelve

/-- An outer frequency carries either sign on its coefficient of magnitude two. -/
structure Site (n : Nat) where
  point : Cube n
  negative : Bool

def Site.sign {n} (p : Site n) : Int := if p.negative then -1 else 1

private def impulse {n} (p : Cube n) (k : Int) (t : Cube n) := if t = p then k else 0

/-- The coefficient array of a two-point outer bucket. -/
def twoPointBucket {n} (p q : Site n) (t : Cube n) : Int :=
  impulse p.point (2*p.sign) t + impulse q.point (2*q.sign) t

private theorem char_add (n) (p q y : Cube n) :
    character n (vxor n p q) y = character n p y * character n q y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a,p⟩ := p; obtain ⟨b,q⟩ := q; obtain ⟨c,y⟩ := y
    cases a <;> cases b <;> cases c <;> simp [vxor,character,ih,Int.neg_mul,Int.mul_neg]

private theorem transform_shift (n) (f : Cube n → Int) (p x : Cube n) :
    walsh n (fun t => f (vxor n p t)) x = character n p x * walsh n f x := by
  induction n with
  | zero => simp [walsh,character,vxor]
  | succ n ih =>
    obtain ⟨b,p⟩ := p; obtain ⟨a,x⟩ := x
    have l := ih (fun t => f (false,t)) p x
    have r := ih (fun t => f (true,t)) p x
    try dsimp only at l r
    cases a <;> cases b <;> simp [walsh,vxor,character,l,r,Int.mul_add,Int.mul_sub,Int.neg_mul] <;> omega

private theorem transform_scale (n) (k : Int) (f : Cube n → Int) (y) :
    walsh n (fun t => k*f t) y = k*walsh n f y := by
  induction n with
  | zero => rfl
  | succ n ih => obtain ⟨b,y⟩ := y; cases b <;> simp [walsh,ih,Int.mul_add,Int.mul_sub]

private theorem transform_impulse {n} (p : Cube n) (k : Int) (y) :
    walsh n (impulse p k) y = k * character n p y := by
  have eq : impulse p k = fun t => spike n k (vxor n p t) := by
    funext t
    by_cases h : p = t
    · simp [impulse,h,(xor_origin_iff n t t).mpr rfl,spike_origin]
    · simp [impulse,Ne.symm h,spike_off n k _ (fun e => h ((xor_origin_iff n p t).mp e))]
  rw [eq,transform_shift,walsh_spike,Int.mul_comm]

def term {n} (p : Site n) (y : Cube n) := p.sign * character n p.point y

theorem term_sign {n} (p : Site n) (y : Cube n) :
    term p y = 1 ∨ term p y = -1 := by
  rcases character_sign n p.point y with e|e <;> cases h : p.negative <;> simp [term,Site.sign,h,e]

theorem transform_bucket {n} (p q : Site n) (y) :
    walsh n (twoPointBucket p q) y = 2*(term p y + term q y) := by
  unfold twoPointBucket
  rw [walsh_add,transform_impulse,transform_impulse]
  simp [term,Int.mul_assoc,Int.mul_add]

private def amplitude (z : Int) := z = 8 ∨ z = -8

private theorem local_phase (z a b c d e f : Int)
    (sa : a=1 ∨ a= -1) (sb : b=1 ∨ b= -1) (sc : c=1 ∨ c= -1)
    (sd : d=1 ∨ d= -1) (se : e=1 ∨ e= -1) (sf : f=1 ∨ f= -1)
    (hh : amplitude (z + 2*(a+b) + (2*(c+d)+2*(e+f))))
    (ht : amplitude (z - 2*(a+b) + (2*(c+d)-2*(e+f))))
    (th : amplitude (z + 2*(a+b) - (2*(c+d)+2*(e+f))))
    (tt : amplitude (z - 2*(a+b) - (2*(c+d)-2*(e+f)))) :
    a+b=0 ∨ z + 4*(a*c*e) = 0 := by
  rcases sa with rfl|rfl <;> rcases sb with rfl|rfl <;> rcases sc with rfl|rfl <;>
    rcases sd with rfl|rfl <;> rcases se with rfl|rfl <;> rcases sf with rfl|rfl <;>
    simp [amplitude] at * <;> omega

private theorem xor_right_inj (n) (p q t : Cube n) (eq : vxor n p t = vxor n q t) : p=q := by
  induction n with
  | zero => cases p; cases q; rfl
  | succ n ih =>
    obtain ⟨a,p⟩ := p; obtain ⟨b,q⟩ := q; obtain ⟨c,t⟩ := t
    have tail := ih p q t (congrArg Prod.snd eq)
    have head := congrArg Prod.fst eq
    cases a <;> cases b <;> cases c <;> simp_all [vxor] <;> cases eq

/-- A signed single-coefficient section and three two-point doubled sections
cannot have constant Walsh magnitude eight. The three nonzero outer labels
are the nonzero elements of a two-dimensional quotient. -/
theorem no_three_pair_buckets {n} (f : Cube (n+2) → Int) (p q r s u v : Site n)
    (distinct : p.point ≠ q.point)
    (single : ∀ t, signedOrZero (f (false,false,t)))
    (first : ∀ t, f (false,true,t) = twoPointBucket p q t)
    (second : ∀ t, f (true,false,t) = twoPointBucket r s t)
    (third : ∀ t, f (true,true,t) = twoPointBucket u v t) :
    ¬ Flat64 (n+2) f := by
  intro hf
  let inner := fun t => f (false,false,t)
  let w := vxor n (vxor n p.point r.point) u.point
  let k := 4*(p.sign*r.sign*u.sign)
  let residual := fun t => inner t + impulse w k t
  have prod (y) : k*character n w y = 4*(term p y*term r y*term u y) := by
    simp only [k,w,term,char_add]
    ac_rfl
  have phase (y) : term p y + term q y = 0 ∨ walsh n residual y = 0 := by
    have four (a b : Bool) := signs_of_square _ (hf (a,b,y))
    have hh := four false false; have ht := four false true
    have th := four true false; have tt := four true true
    simp only [walsh,Bool.false_eq_true,↓reduceIte,funext first,funext second,funext third,
      transform_bucket] at hh ht th tt
    have rule := local_phase (walsh n inner y) _ _ _ _ _ _
      (term_sign p y) (term_sign q y) (term_sign r y) (term_sign s y)
      (term_sign u y) (term_sign v y) hh ht th tt
    simpa only [residual,walsh_add,transform_impulse,prod] using rule
  have zero := walsh_injective n
    (fun t => p.sign*residual (vxor n p.point t) + q.sign*residual (vxor n q.point t))
    (fun _ => 0) (fun y => by
      rw [walsh_add,transform_scale,transform_scale,transform_shift,transform_shift,walsh_zero]
      rcases phase y with h|h
      · change p.sign*character n p.point y + q.sign*character n q.point y = 0 at h
        rw [← Int.mul_assoc,← Int.mul_assoc,← Int.add_mul,h,Int.zero_mul]
      · simp [h]) (vxor n p.point w)
  let t := vxor n q.point (vxor n p.point w)
  have ne : t ≠ w := by
    intro e
    have h : vxor n p.point (vxor n p.point w) = vxor n q.point (vxor n p.point w) := by
      rw [xor_twice]; exact e.symm
    exact distinct (xor_right_inj _ _ _ _ h)
  rw [xor_twice] at zero
  change p.sign*(inner w + impulse w k w) + q.sign*(inner t + impulse w k t) = 0 at zero
  simp only [impulse,if_pos rfl,if_neg ne,Int.add_zero] at zero
  have sw := single w; have st := single t
  change signedOrZero (inner w) at sw
  change signedOrZero (inner t) at st
  unfold signedOrZero at sw st
  cases hp : p.negative <;> cases hq : q.negative <;> cases hr : r.negative <;> cases hu : u.negative <;>
    simp [k,Site.sign,hp,hq,hr,hu] at zero <;> omega

def label {n} (y : Cube n) (k : Int) (t : Cube n) := decide (character n t y ≠ k)

def liftLabel {n} (f : Cube n → Int) (y : Cube n) (k : Int) (t : Cube (n+1)) :=
  if t.1 = label y k t.2 then f t.2 else 0

theorem lifted_flat {n} (f : Cube n → Int) (hf : Flat64 n f) (y : Cube n) (k : Int)
    (hk : k = 1 ∨ k = -1) : Flat64 (n+1) (liftLabel f y k) := by
  let l := fun t => liftLabel f y k (false,t)
  let r := fun t => liftLabel f y k (true,t)
  have plus : (fun t => l t + r t) = f := by
    funext t; cases e : label y k t <;> simp [l,r,liftLabel,e]
  have minus : (fun t => l t - r t) = (fun t => k*(f t * character n t y)) := by
    funext t; rcases hk with h|h <;> rcases character_sign n t y with e|e <;>
      simp [l,r,liftLabel,label,e,h]
  rintro ⟨b,x⟩
  have a := walsh_add n l r x
  have d := walsh_sub n l r x
  rw [plus] at a; rw [minus,transform_scale,modulate] at d
  cases b
  · change (walsh n l x + walsh n r x) * (walsh n l x + walsh n r x) = 64; rw [←a]; exact hf x
  · change (walsh n l x - walsh n r x) * (walsh n l x - walsh n r x) = 64; rw [←d]
    rcases hk with h|h <;> simpa [h,Int.neg_mul,Int.mul_neg] using hf (vxor n x y)

theorem listed_pair {n} (g : Cube n → Int) (shape : ∀ t, g t = 0 ∨ doubled (g t))
    (num : countMag n 2 g = 2) : ∃ p q : Site n, p.point ≠ q.point ∧ g = twoPointBucket p q := by
  let test := fun t => decide (g t = 2 ∨ g t = -2)
  let xs := (cubeList n).filter test
  have len : xs.length = 2 := by
    have hc := count_flags_list n test
    change total n (fun t => if g t = 2 ∨ g t = -2 then 1 else 0) = 2 at num
    simp only [test,decide_eq_true_eq] at hc
    change ((cubeList n).filter test).length = 2
    rw [← List.countP_eq_length_filter]; dsimp [test]; omega
  have mem (t) : t ∈ xs ↔ doubled (g t) := by simp [xs,test,doubled,cube_mem]
  have nd : xs.Nodup := (cube_nodup n).filter _
  have positions : ∃ p q : Cube n, p≠q ∧ ∀ t, doubled (g t) ↔ t=p ∨ t=q := by
    match xs,len,nd,mem with
    | p::q::[], _, hn, hm => exact ⟨p,q,by simpa using hn,fun t => by simpa using (hm t).symm⟩
    | [], h, _, _ => contradiction
    | _::[], h, _, _ => simp at h
    | _::_::_::_, h, _, _ => simp only [List.length_cons] at h; omega
  obtain ⟨p,q,diff,occupy⟩ := positions
  let site := fun t => Site.mk t (decide (g t = -2))
  have sign (t) (h : doubled (g t)) : 2*(site t).sign = g t := by
    rcases h with v|v <;> simp [site,Site.sign,v]
  have hp := sign p ((occupy p).mpr (.inl rfl)); have hq := sign q ((occupy q).mpr (.inr rfl))
  refine ⟨site p,site q,diff,?_⟩
  funext t; unfold twoPointBucket impulse; change _ = (if t=p then _ else 0) + (if t=q then _ else 0)
  by_cases ep : t=p
  · simp [ep,diff,hp]
  · by_cases eq : t=q
    · simp [eq,Ne.symm diff,hq]
    · have h := shape t
      have no : ¬ doubled (g t) := fun hd => (occupy t).mp hd |>.elim ep eq
      simp [ep,eq,h.resolve_right no]

private theorem opposite_four {n} (f : Cube n → Int) (hf : Flat64 n f)
    (shape : ∀ t, signedOrZero (f t) ∨ doubled (f t)) (u : OddNormal f)
    (nc : ¬∀ t, f t ≠ 0 → character n t u.axis = u.sign) :
    4 ≤ total n (fun t => if label u.axis u.sign t then atMag 2 (f t) else 0) := by
  have hk := u.isSign
  have opp : -u.sign = 1 ∨ -u.sign = -1 := by omega
  let outside := fun t => if label u.axis u.sign t then atMag 2 (f t) else 0
  have eq (t) : max (slice n f u.axis (-u.sign) t) (-(slice n f u.axis (-u.sign) t)) = 2*outside t := by
    by_cases hit : character n t u.axis = u.sign
    · have miss : character n t u.axis ≠ -u.sign := by omega
      rcases hk with h|h <;> simp [outside,label,slice,hit,h]
    · have hs := character_sign n t u.axis
      have ho : character n t u.axis = -u.sign := by omega
      have ev : f t % 2 = 0 := by
        apply Classical.byContradiction; intro h; exact hit (u.constant t h)
      rcases shape t with (h|h|h)|(h|h) <;> rcases hk with k|k <;> simp [h,atMag,outside,label,slice,ho,k] at ev ⊢ <;> decide
  have hm : mass n (slice n f u.axis (-u.sign)) = 2*total n outside := by
    rw [←total_mul]; exact congrArg (total n) (funext eq)
  apply Classical.byContradiction; intro small
  change ¬4 ≤ total n outside at small
  have hz := small_slice_zero n f (fun x => signs_of_square _ (hf x)) u.axis (-u.sign) opp (by omega)
  apply nc; intro t nonzero
  by_cases eq : character n t u.axis = u.sign
  · exact eq
  · have hs := character_sign n t u.axis
    have opp' : character n t u.axis = -u.sign := by omega
    exact (nonzero (by simpa [slice,opp'] using hz t)).elim

private theorem product_label {n f} (u v : @OddNormal n f) (t : Cube n) :
    label (u.product v).axis (u.product v).sign t = (label u.axis u.sign t ^^ label v.axis v.sign t) := by
  rcases u.isSign with a|a <;> rcases v.isSign with b|b <;>
    rcases character_sign n t u.axis with c|c <;> rcases character_sign n t v.axis with d|d <;>
    simp [label,OddNormal.product,character_xor,a,b,c,d]

private def selectCell {n} (p q : Cube n → Bool) (b c : Bool) (w : Cube n → Int) (t : Cube n) :=
  if b=p t ∧ c=q t then w t else 0

private theorem cell_counts {n} (p q : Cube n → Bool) (w : Cube n → Int) :
    let C := fun b c => total n (selectCell p q b c w)
    total n w = C false false + C false true + C true false + C true true ∧
    total n (fun t => if p t then w t else 0) = C true false + C true true ∧
    total n (fun t => if q t then w t else 0) = C false true + C true true ∧
    total n (fun t => if p t ^^ q t then w t else 0) = C false true + C true false := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩ <;> repeat rw [←total_add]
  all_goals
    apply congrArg (total n); funext t
    cases a : p t <;> cases b : q t <;> simp [selectCell,a,b]

private theorem no_doubles {n} (g : Cube n → Int) (num : countMag n 2 g = 0) (t : Cube n) :
    ¬ doubled (g t) := by
  intro hd
  have bound := total_mono n (indicatorAt t) (fun s => atMag 2 (g s)) (by
    intro s
    by_cases e : s=t
    · rcases hd with h|h <;> simp [e,h,indicatorAt,atMag]
    · simp [e,indicatorAt]; unfold atMag; split <;> decide)
  rw [indicator_total] at bound; change 1 ≤ countMag n 2 g at bound; omega

/-- With at most six doubled positions in an amplitude-eight row, two
odd-support normals that are both nonconstant on the whole support have
constant product there. This applies before restricting to the affine
span of the row. -/
theorem two_cuts_dependent {n} (f : Cube n → Int) (hf : Flat64 n f)
    (shape : ∀ t, signedOrZero (f t) ∨ doubled (f t)) (few : countMag n 2 f ≤ 6)
    (u v : OddNormal f)
    (hu : ¬∀ t, f t ≠ 0 → character n t u.axis = u.sign)
    (hv : ¬∀ t, f t ≠ 0 → character n t v.axis = v.sign) :
    ∀ t, f t ≠ 0 → character n t (u.product v).axis = (u.product v).sign := by
  apply Classical.byContradiction; intro hprod
  let p := label u.axis u.sign; let q := label v.axis v.sign
  let g := liftLabel (liftLabel f v.axis v.sign) (false,u.axis) u.sign
  have flat := lifted_flat _ (lifted_flat f hf v.axis v.sign v.isSign) (false,u.axis) u.sign u.isSign
  change Flat64 (n+2) g at flat
  have cell (b c : Bool) (t : Cube n) : g (b,c,t) = selectCell p q b c f t := by
    have e : label (n:=n+1) (false,u.axis) u.sign (c,t) = p t := by simp [p,label,character]
    simp only [g,liftLabel,e]
    by_cases a : b=p t <;> by_cases d : c=q t <;> simp [selectCell,a,d,q] at *
  let w := fun t => atMag 2 (f t)
  let C := fun b c => total n (selectCell p q b c w)
  let row := fun (b c : Bool) (t : Cube n) => g (b,c,t)
  have count (b c) : countMag n 2 (row b c) = C b c := by
    apply congrArg (total n); funext t
    by_cases e : b=p t ∧ c=q t <;> simp [row,cell,selectCell,e,w,atMag]
  obtain ⟨all,one,two,both⟩ := cell_counts p q w
  have l := opposite_four f hf shape u hu; have r := opposite_four f hf shape v hv
  have z := opposite_four f hf shape (u.product v) hprod
  simp only [product_label] at z
  change 4 ≤ total n (fun t => if p t then w t else 0) at l
  change 4 ≤ total n (fun t => if q t then w t else 0) at r
  change 4 ≤ total n (fun t => if p t ^^ q t then w t else 0) at z
  rw [one] at l; rw [two] at r; rw [both] at z
  change total n w ≤ 6 at few; rw [all] at few
  change 4 ≤ C true false + C true true at l
  change 4 ≤ C false true + C true true at r
  change 4 ≤ C false true + C true false at z
  change C false false + C false true + C true false + C true true ≤ 6 at few
  have nn := count_nonneg n 2 (row false false); rw [count] at nn
  have zero : countMag n 2 (row false false) = 0 := by rw [count]; omega
  have sides (b c : Bool) (nz : b=true ∨ c=true) : countMag n 2 (row b c) = 2 := by
    rw [count]; cases b <;> cases c <;> simp at nz <;> omega
  have vals (b c t) : signedOrZero (row b c t) ∨ doubled (row b c t) := by
    unfold row; rw [cell]; unfold selectCell; split
    · exact shape t
    · exact Or.inl (Or.inl rfl)
  have inn (t) : signedOrZero (row false false t) := (vals _ _ _).resolve_right (no_doubles _ zero t)
  have outer (b c : Bool) (nz : b=true ∨ c=true) (t) : row b c t = 0 ∨ doubled (row b c t) := by
    by_cases odd : f t % 2 ≠ 0
    · have pl : p t = false := by simp [p,label,u.constant t odd]
      have ql : q t = false := by simp [q,label,v.constant t odd]
      cases b <;> cases c <;> simp [row,cell,selectCell,pl,ql] at nz ⊢
    · unfold row; rw [cell]; unfold selectCell; split
      · rcases shape t with (h|h|h)|h
        · exact Or.inl h
        · simp [h] at odd
        · simp [h] at odd
        · exact Or.inr h
      · exact Or.inl rfl
  obtain ⟨a,b,ab,fst⟩ := listed_pair (row false true) (outer _ _ (.inr rfl)) (sides _ _ (.inr rfl))
  obtain ⟨c,d,_,snd⟩ := listed_pair (row true false) (outer _ _ (.inl rfl)) (sides _ _ (.inl rfl))
  obtain ⟨e,h,_,trd⟩ := listed_pair (row true true) (outer _ _ (.inl rfl)) (sides _ _ (.inl rfl))
  exact no_three_pair_buckets g a b c d e h ab inn (congrFun fst) (congrFun snd) (congrFun trd) flat

end Walsh64.CapTwelve
