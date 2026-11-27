import Walsh64.CapTwelve
import Walsh64.GaussianRow

namespace Walsh64.CapSixteen

open CapTwelve (Site term term_sign twoPointBucket transform_bucket)

/-- The four nonzero quotient labels are the odd-parity points of the
three-dimensional cube. Their only linear relation uses all four. -/
def bucketRow {n} (inner a b c d : Cube n → Int) : Cube (n+3) → Int
  | (false,false,false,t) => inner t
  | (false,false,true,t) => a t
  | (false,true,false,t) => b t
  | (true,false,false,t) => c t
  | (true,true,true,t) => d t
  | _ => 0

private def eight (v : Int) : Prop := v=8 ∨ v= -8

private theorem simultaneous (z a b c d : Int)
    (ha : a=0 ∨ a=4 ∨ a= -4) (hb : b=0 ∨ b=4 ∨ b= -4)
    (hc : c=0 ∨ c=4 ∨ c= -4) (hd : d=0 ∨ d=4 ∨ d= -4)
    (h0 : eight (z+a + b + (c+d))) (h1 : eight (z-a + b + (c-d)))
    (h2 : eight (z+a - b + (c-d))) (h3 : eight (z-a - b + (c+d)))
    (h4 : eight (z+a + b - (c+d))) (h5 : eight (z-a + b - (c-d)))
    (h6 : eight (z+a - b - (c-d))) (h7 : eight (z-a - b - (c+d))) :
    (a=0 ∧ eight z) ∨ (a≠0 ∧ z=0) := by
  rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;>
    rcases hc with rfl|rfl|rfl <;> rcases hd with rfl|rfl|rfl <;>
    simp [eight] at * <;> omega

private theorem rangeBucket {n} (p q : Site n) (y) :
    let a := walsh n (twoPointBucket p q) y
    a=0 ∨ a=4 ∨ a= -4 := by
  dsimp only; rw [transform_bucket]
  have sp := term_sign p y; have sq := term_sign q y; omega

/-- At each dual point the inner Walsh value is a signed eight exactly
when the first two-point bucket cancels. The other half has zero value. -/
theorem bucket_phase {n} (inner : Cube n → Int) (p q r s u v h j : Site n)
    (flat : Flat64 _ (bucketRow inner (twoPointBucket p q) (twoPointBucket r s)
      (twoPointBucket u v) (twoPointBucket h j))) (y : Cube n) :
    (term p y + term q y = 0 ∧ (walsh n inner y = 8 ∨ walsh n inner y = -8)) ∨
    (term p y + term q y ≠ 0 ∧ walsh n inner y = 0) := by
  have rule (a b c : Bool) := signs_of_square _ (flat (a,b,c,y))
  have h0 := rule false false false; have h1 := rule false false true
  have h2 := rule false true false; have h3 := rule false true true
  have h4 := rule true false false; have h5 := rule true false true
  have h6 := rule true true false; have h7 := rule true true true
  simp only [walsh,bucketRow,walsh_zero,Int.add_zero,Int.zero_add,Int.sub_zero,
    Int.zero_sub,Bool.false_eq_true,↓reduceIte] at h0 h1 h2 h3 h4 h5 h6 h7
  have out := simultaneous (walsh n inner y) _ _ _ _
    (rangeBucket p q y) (rangeBucket r s y) (rangeBucket u v y) (rangeBucket h j y)
    h0 (by simpa only [eight,Int.sub_eq_add_neg,Int.neg_neg] using h1)
    (by simpa only [eight,Int.sub_eq_add_neg,Int.neg_neg] using h2)
    (by simpa only [eight,Int.sub_eq_add_neg,Int.neg_neg] using h3)
    (by simpa only [eight,Int.sub_eq_add_neg,Int.neg_neg] using h4)
    (by simpa only [eight,Int.sub_eq_add_neg,Int.neg_neg] using h5)
    (by simpa only [eight,Int.sub_eq_add_neg,Int.neg_neg] using h6)
    (by simpa only [eight,Int.sub_eq_add_neg,Int.neg_neg] using h7)
  rw [transform_bucket] at out
  unfold eight at out; omega

private theorem char_add (n) (p q y : Cube n) :
    character n (vxor n p q) y = character n p y * character n q y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a,p⟩ := p; obtain ⟨b,q⟩ := q; obtain ⟨c,y⟩ := y
    cases a <;> cases b <;> cases c <;> simp [vxor,character,ih,Int.neg_mul,Int.mul_neg]

private theorem bit_phase (a b d : Bool) (P Q Z : Int) (hp : P=1 ∨ P= -1)
    (hq : Q=1 ∨ Q= -1) (eq : P*Q = (if d then -1 else 1))
    (ph : ((if a then -P else P) + (if b then -Q else Q) = 0 ∧ eight Z) ∨
      ((if a then -P else P) + (if b then -Q else Q) ≠ 0 ∧ Z=0)) :
    if d = (a ^^ b) then Z = 0 else eight Z := by
  cases a <;> cases b <;> cases d <;> rcases hp with rfl|rfl <;> rcases hq with rfl|rfl <;>
    simp_all

private theorem half_sections {n} (inner : Cube (n+1) → Int)
    (single : ∀ t, signedOrZero (inner t))
    (p q : Site (n+1)) (distinct : p.point ≠ q.point)
    (phase : ∀ y : Cube (n+1),
      (term p y + term q y = 0 ∧ (walsh (n+1) inner y = 8 ∨ walsh (n+1) inner y = -8)) ∨
      (term p y + term q y ≠ 0 ∧ walsh (n+1) inner y = 0)) :
    ∃ c : Axis n (vxor (n+1) p.point q.point),
      PlaneFoldRow n (fun v => inner (c.pos (false,v))) ∧
      ∀ b v, inner (c.pos (b,v)) ≠ 0 → inner (c.pos (false,v)) ≠ 0 := by
  let d := vxor (n+1) p.point q.point
  let c := chooseAxis n d (fun eq => distinct ((xor_origin_iff _ _ _).mp eq))
  let g := fun t => inner (c.pos t)
  let active := p.negative ^^ q.negative
  have halves (b : Bool) (y : Cube n) :
      if b=active then walsh (n+1) g (b,y) = 0 else eight (walsh (n+1) g (b,y)) := by
    have law := c.coordinates.law (headDir n) (b,y)
    simp only [Axis.coordinates,Int.one_mul,frame_head] at law
    have prod : character _ p.point (c.dual (b,y)) * character _ q.point (c.dual (b,y)) =
        (if b then -1 else 1) := by
      rw [← char_add]; change character (n+1) d (c.dual (b,y)) = _
      rw [←law]; cases b <;> simp [headDir,character,PlaneRank.char_zero]
    change (if b=active then walsh (n+1) (fun t => inner (c.pos t)) (b,y) = 0 else _)
    simp only [g,frame_walsh]
    apply bit_phase p.negative q.negative b _ _ _ (character_sign _ _ _) (character_sign _ _ _) prod
    have ph := phase (c.dual (b,y))
    cases hp : p.negative <;> cases hq : q.negative <;> simpa [term,CapTwelve.Site.sign,hp,hq,eight] using ph
  have zero (v : Cube n) : fold n g active v = 0 := walsh_injective n _ (fun _ => 0) (fun y => by
    rw [walsh_fold,walsh_zero]; simpa only [if_pos rfl] using halves active y) v
  let left := fun v => g (false,v)
  have amp (y : Cube n) : walsh n left y = 4 ∨ walsh n left y = -4 := by
    have off := halves false y; have on := halves true y
    change walsh n (fun t => g (false,t)) y = 4 ∨ walsh n (fun t => g (false,t)) y = -4
    cases h : active <;> simp only [h,eight,walsh,Bool.false_eq_true,Bool.true_eq_false,
      ↓reduceIte] at off on <;> omega
  refine ⟨c,⟨amp,fun v => Or.inl (single _)⟩,?_⟩
  intro b v nonzero hz
  have zeroAt := zero v
  change g (false,v) = 0 at hz
  change g (b,v) ≠ 0 at nonzero
  cases b <;> cases t : active <;> simp [fold,t,hz] at zeroAt nonzero <;> omega

theorem axis_add {n d} (c : Axis n d) (v w : Cube (n+1)) :
    c.pos (vxor _ v w) = vxor _ (c.pos v) (c.pos w) := by
  obtain ⟨q,_,eq⟩ := List.mem_map.mp (c.perm.symm.mem_iff.mp (cube_mem _ (vxor _ (c.pos v) (c.pos w))))
  rw [←eq]; apply congrArg c.pos
  apply Classical.byContradiction; intro neq
  obtain ⟨x,hx⟩ := separates _ _ _ neq
  have law (u : Cube (n+1)) : character _ u x = character _ (c.pos u) (c.dual x) :=
    by simpa only [Axis.coordinates,Int.one_mul] using c.coordinates.law u x
  apply hx; rw [char_add,law q,eq,char_add,law v,law w]

open PlaneRank (rank InSpan lift hRank)

private theorem rank_image {n m} (l : Cube n → Cube m) (lz : l (origin n) = origin m)
    (add : ∀ a b, l (vxor n a b) = vxor m (l a) (l b)) (xs : List (Cube n)) :
    rank (xs.map l) ≤ rank xs := by
  classical
  have image {ys : List (Cube n)} {t} (h : InSpan ys t) : InSpan (ys.map l) (l t) := by
    induction h with
    | zero => rw [lz]; exact .zero
    | point hit => exact .point (List.mem_map.mpr ⟨_,hit,rfl⟩)
    | add _ _ p q => rw [add]; exact .add p q
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons p xs ih =>
    simp only [List.map_cons,PlaneRank.rank_cons]
    by_cases mem : InSpan xs p
    · rw [if_pos mem,if_pos (image mem)]; exact ih
    · rw [if_neg mem]; split <;> omega

private theorem rank_paired {n d} (inner : Cube (n+1) → Int) (c : Axis n d)
    (row : PlaneFoldRow n (fun v => inner (c.pos (false,v))))
    (same : ∀ b v, inner (c.pos (b,v)) ≠ 0 → inner (c.pos (false,v)) ≠ 0) :
    hRank (foldSupport inner) ≤ 8 := by
  let left := fun v => inner (c.pos (false,v))
  let L : Cube (n+1) → Cube (n+2) := fun v => (v.1,c.pos (false,v.2))
  let xs := (foldSupport left).map lift
  let key : Cube (n+2) := (false,d)
  have lz : L (origin (n+1)) = origin (n+2) :=
    Prod.ext rfl ((frame_zero_iff c _).mpr rfl)
  have la (a b : Cube (n+1)) : L (vxor _ a b) = vxor _ (L a) (L b) := by
    obtain ⟨s,a⟩ := a; obtain ⟨t,b⟩ := b
    exact Prod.ext rfl (axis_add c (false,a) (false,b))
  have high := rank_image L lz la xs
  have low : hRank (foldSupport inner) ≤ rank (key::xs.map L) := by
    apply PlaneRank.rank_mono; intro v hv
    obtain ⟨p,mp,rfl⟩ := List.mem_map.mp hv
    obtain ⟨⟨b,t⟩,_,ep⟩ := List.mem_map.mp (c.perm.symm.mem_iff.mp (cube_mem _ p))
    subst p
    have hit := (mem_foldSupport _ _).mp mp
    have lt : lift t ∈ xs := List.mem_map.mpr ⟨t,(mem_foldSupport left t).mpr (same b t hit),rfl⟩
    have base : InSpan (key::xs.map L) (L (lift t)) :=
      .point (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,lt,rfl⟩))
    cases b
    · exact base
    · have join := InSpan.add base (InSpan.point (List.mem_cons_self (a:=key) (l:=xs.map L)))
      have eq : vxor (n+2) (L (lift t)) key = lift (c.pos (true,t)) := by
        change (true,vxor _ (c.pos (false,t)) d) = (true,c.pos (true,t))
        exact Prod.ext rfl ((congrArg (vxor _ (c.pos (false,t))) (c.axis t).symm).trans
          (xor_twice _ _ _))
      exact eq ▸ join
  have cap := GaussianRow.folded_row_budget row
  change rank xs + _ ≤ 7 at cap
  rw [PlaneRank.rank_cons] at low
  split at low <;> omega

/-- A full-rank assumption on the given coordinates is unnecessary for
the homogeneous rank bound on the original signed coefficient support. -/
theorem four_bucket_hRank {n} (inner : Cube n → Int) (p q r s u v h j : Site n)
    (distinct : p.point ≠ q.point) (single : ∀ t, signedOrZero (inner t))
    (flat : Flat64 _ (bucketRow inner (twoPointBucket p q) (twoPointBucket r s)
      (twoPointBucket u v) (twoPointBucket h j))) : hRank (foldSupport inner) ≤ 8 := by
  cases n with
  | zero => exact (distinct (@Subsingleton.elim Unit inferInstance p.point q.point)).elim
  | succ n =>
    obtain ⟨c,row,same⟩ := half_sections inner single p q distinct (bucket_phase _ _ _ _ _ _ _ _ _ flat)
    exact rank_paired inner c row same

/-- A signed spectrum whose Walsh support is an affine hyperplane, with
nonzero values of magnitude eight, has full affine span only through
dimension seven. The two sections along the normal are signed copies. -/
theorem dimension_of_dual_half {n} (inner : Cube (n+1) → Int)
    (single : ∀ t, signedOrZero (inner t)) (full : FullAffine (n+1) inner)
    (p q : Site (n+1)) (distinct : p.point ≠ q.point)
    (phase : ∀ y : Cube (n+1),
      (term p y + term q y = 0 ∧ (walsh (n+1) inner y = 8 ∨ walsh (n+1) inner y = -8)) ∨
      (term p y + term q y ≠ 0 ∧ walsh (n+1) inner y = 0)) : n+1 ≤ 7 := by
  obtain ⟨c,row,same⟩ := half_sections inner single p q distinct phase
  have budget := rank_paired inner c row same
  have nonempty : foldSupport inner ≠ [] := by
    intro h
    have z : (fun t => inner (c.pos (false,t))) = fun _ => 0 := by
      funext t; apply Classical.byContradiction; intro nz
      have hit := (mem_foldSupport inner _).mpr nz; rw [h] at hit; contradiction
    have bad := row.flat (origin n); rw [z,walsh_zero] at bad; omega
  have low := PlaneRank.full_hRank _ nonempty (fun y k con => full y k (fun t ht =>
    con t ((mem_foldSupport _ _).mpr ht)))
  omega

/-- Four two-point exterior buckets of projected rank three in the
sixteen-pair case force the affine dimension of the signed inner row to be
at most seven whenever these inner coordinates are its affine hull. -/
theorem four_bucket_dimension {n} (inner : Cube (n+1) → Int) (p q r s u v h j : Site (n+1))
    (distinct : p.point ≠ q.point) (single : ∀ t, signedOrZero (inner t))
    (full : FullAffine (n+1) inner)
    (flat : Flat64 _ (bucketRow inner (twoPointBucket p q) (twoPointBucket r s)
      (twoPointBucket u v) (twoPointBucket h j))) : n+1 ≤ 7 :=
  dimension_of_dual_half _ single full p q distinct (bucket_phase _ _ _ _ _ _ _ _ _ flat)

end Walsh64.CapSixteen
