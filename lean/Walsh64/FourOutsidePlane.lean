import Walsh64.SmallReduction

namespace Walsh64

private theorem char_left (n) (p q y : Cube n) :
    character n (vxor n p q) y = character n p y * character n q y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a,p⟩ := p; obtain ⟨b,q⟩ := q; obtain ⟨c,y⟩ := y
    cases a <;> cases b <;> cases c <;> simp [vxor,character,ih,Int.neg_mul,Int.mul_neg]

private theorem sign_product (a b c d : Int)
    (ha : a=1 ∨ a= -1) (hb : b=1 ∨ b= -1) (hc : c=1 ∨ c= -1) (hd : d=1 ∨ d= -1)
    (h : (a+b+c+d)%4 = 0) : a*b*c*d = 1 := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;>
    rcases hd with rfl|rfl <;> revert h <;> decide

private theorem times_sign {a b : Int} (ha : a=1 ∨ a= -1) (hb : b=1 ∨ b= -1) :
    a*b=1 ∨ a*b= -1 := by rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> decide

/-- Four signed frequencies with transform divisible by four form an affine plane
if distinct, and their signs have positive product. -/
theorem four_term_plane {n} (p q r s : Cube n) (a b c d : Int)
    (ha : a=1 ∨ a= -1) (hb : b=1 ∨ b= -1) (hc : c=1 ∨ c= -1) (hd : d=1 ∨ d= -1)
    (div4 : ∀ y, (a*character n p y + b*character n q y +
                   c*character n r y + d*character n s y)%4 = 0) :
    vxor n p q = vxor n r s ∧ a*b*c*d = 1 := by
  have atZero := div4 (origin n)
  simp only [char_at_origin,Int.mul_one] at atZero
  have signs := sign_product _ _ _ _ ha hb hc hd atZero
  refine ⟨?_,signs⟩
  apply Classical.byContradiction; intro neq
  obtain ⟨y,hy⟩ := separates n _ _ neq
  simp only [char_left] at hy
  have h := sign_product _ _ _ _ (times_sign ha (character_sign n p y))
    (times_sign hb (character_sign n q y)) (times_sign hc (character_sign n r y))
    (times_sign hd (character_sign n s y)) (div4 y)
  have rearr : (a*character n p y)*(b*character n q y)*(c*character n r y)*(d*character n s y) =
      (a*b*c*d)*((character n p y*character n q y)*(character n r y*character n s y)) := by ac_rfl
  rw [rearr,signs,Int.one_mul] at h
  rcases times_sign (character_sign n p y) (character_sign n q y) with l|l <;>
    rcases times_sign (character_sign n r y) (character_sign n s y) with k|k <;> simp_all

private theorem sum_filter {α} (xs : List α) (pick : α → Bool) (g : α → Int) :
    (xs.map (fun t => if pick t then g t else 0)).sum = ((xs.filter pick).map g).sum := by
  induction xs with
  | nil => rfl
  | cons t xs ih => cases h : pick t <;> simp [List.filter,h,ih]

/-- The four actual doubled positions of the inactive row in the 48-point
branch are distinct coplanar points with an even number of negative signs. -/
theorem four_outside_plane {n a i} (rows : BranchPair n a i) (weight : countMag n 1 a = 48)
    (u : OddNormal a) (hu : u.axis ≠ origin n) :
    ∃ p q r s : Cube n,
      (cubeList n).filter (fun t => decide (atMag 2 (i t) = 1)) = [p,q,r,s] ∧
      [p,q,r,s].Nodup ∧ vxor n p q = vxor n r s ∧
      (i p / 2)*(i q / 2)*(i r / 2)*(i s / 2) = 1 := by
  let pick := fun t => decide (atMag 2 (i t) = 1)
  let pts := (cubeList n).filter pick
  have counts := rows.counts
  have cardinal : countMag n 2 i = 4 := by omega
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
    · have out := four_doubles_outside rows weight u hu t h
      have sig := character_sign n t u.axis; have := u.isSign
      have eqc : character n t u.axis = -u.sign := by omega
      simp [slice,eqc,pick,h]
    · simp only [pick,h,decide_false,Bool.false_eq_true,↓reduceIte,slice]
      split
      · rename_i hit
        have even : i t % 2 = 0 := by
          apply Classical.byContradiction; intro odd
          have h' := u.constant t (by rwa [rows.sameOdd])
          have us := u.isSign
          omega
        rcases rows.inactiveValues t with (z|z|z)|(z|z) <;> simp [atMag,z] at even h ⊢
      · rfl
  have div4 (y) : ((i p/2)*character n p y + (i q/2)*character n q y +
      (i r/2)*character n r y + (i s/2)*character n s y)%4 = 0 := by
    have h := slice_div_eight n i rows.inactiveFlat u.axis (-u.sign) side y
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
  refine ⟨p,q,r,s,e,?_,four_term_plane _ _ _ _ _ _ _ _ hp.1 hq.1 hr.1 hs.1 div4⟩
  rw [← e]; exact (cube_nodup n).filter pick

/-- The two transforms of complementary frequency slices have disjoint
nonzero sets. On each dual point precisely one is a signed eight. -/
theorem complementary_flat_slices {n} {f : Cube n → Int} (flat : Flat64 n f) (y x : Cube n) :
    let p := walsh n (slice n f y 1) x
    let q := walsh n (slice n f y (-1)) x
    (p = 0 ∧ (q = 8 ∨ q = -8)) ∨ (q = 0 ∧ (p = 8 ∨ p = -8)) := by
  have h := split_transform n f y x
  have h₁ := signs_of_square _ (flat x)
  have h₂ := signs_of_square _ (flat (vxor n x y))
  dsimp only at h ⊢
  omega

/-- On a coset of the plane where the four original singleton-or-zero
coefficients sum to zero, the remaining three two-bit Walsh coefficients,
divided by two, have absolute values 000, a permutation of 110, or a
permutation of 200. These are exactly the local entries used at t=8. -/
theorem balanced_plane_fiber (a b c d : Int)
    (ha : signedOrZero a) (hb : signedOrZero b) (hc : signedOrZero c) (hd : signedOrZero d)
    (balanced : a+b+c+d=0) :
    let x := (a+b-c-d)/2
    let y := (a-b+c-d)/2
    let z := (a-b-c+d)/2
    ((x=0 ∧ y=0 ∧ z=0) ↔ (a=0 ∧ b=0 ∧ c=0 ∧ d=0)) ∧
    (x%2+y%2+z%2)%2=0 ∧
    (x.natAbs,y.natAbs,z.natAbs) ∈ [(0,0,0),(1,1,0),(1,0,1),(0,1,1),(2,0,0),(0,2,0),(0,0,2)] := by
  rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;>
    rcases hc with rfl|rfl|rfl <;> rcases hd with rfl|rfl|rfl <;> revert balanced <;> decide

end Walsh64
