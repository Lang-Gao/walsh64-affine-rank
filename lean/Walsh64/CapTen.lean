import Walsh64.SmallReduction

namespace Walsh64.CapTen

/-- The two folds at a direction with a prescribed unordered pair count. -/
structure DirectionRows (n : Nat) (t : Int) (f : Bool → Cube n → Int) : Prop where
  flat : ∀ b, Flat64 n (f b)
  values : ∀ b t, signedOrZero (f b t) ∨ doubled (f b t)
  common : ∀ b t, f b t % 2 = f false t % 2
  weight : total n (fun x => f false x % 2) = 64 - 2*t
  doubles : ∀ b, 2*countMag n 2 (f b) = t
  full : ∀ y k, (∀ t, f false t ≠ 0 ∨ f true t ≠ 0 → character n t y = k) → y = origin n

structure FoldRows (n : Nat) (t : Int) (f : Bool → Cube n → Int) : Prop extends DirectionRows n t f where
  atMostFive : ∀ b, countMag n 2 (f b) ≤ 5

theorem direction_rows {n} (a : Cube (n+1) → Int) (ha : CubeWitness (n+1) a)
    (d : Cube (n+1)) (hd : d ≠ origin (n+1))
    (t : Int) (count : pairSum (n+1) (fun p => atMag 1 (a p)) d = t) :
    ∃ f, DirectionRows n t f := by
  let c := chooseAxis n d hd
  let g := fun p => a (c.pos p)
  have hg : CubeWitness (n+1) g := frame_witness c a ha
  have ht : pairsAt n 1 g = t := by
    have e := frame_pairs c (fun p => atMag 1 (a p)) (headDir n) (head_nonzero n)
    rw [frame_head,head_pairs,count] at e; exact e
  let f := fun b => fold n g b
  have cnt b := first_fold n g hg.2.1 hg.2.2.2 b
  have values (b t) : signedOrZero (f b t) ∨ doubled (f b t) := by
    rcases hg.2.1 (false,t) with l|l|l <;> rcases hg.2.1 (true,t) with r|r|r <;>
      cases b <;> simp [f,fold,l,r,signedOrZero,doubled]
  refine ⟨f,fun b => flat_fold n g 64 hg.2.2.2 b,values,?_,?_,?_,?_⟩
  · intro b t
    rcases hg.2.1 (false,t) with l|l|l <;> rcases hg.2.1 (true,t) with r|r|r <;>
      cases b <;> simp [f,fold,l,r]
  · have ew : total n (fun t => f false t % 2) = countMag n 1 (f false) := by
      apply congrArg (total n); funext t
      rcases values false t with (h|h|h)|(h|h) <;> simp [h,atMag]
    rw [ew]; change countMag n 1 (fold n g false) = 64 - 2*t
    have hc := (cnt false).2.1; omega
  · intro b; change 2*countMag n 2 (fold n g b) = t
    have hc := (cnt b).2.2; omega
  · intro y k con
    have e : (false,y) = origin (n+1) := hg.1 (false,y) k (by
      rintro ⟨b,t⟩ nz
      have z : f false t ≠ 0 ∨ f true t ≠ 0 := by
        rcases hg.2.1 (false,t) with l|l|l <;> rcases hg.2.1 (true,t) with r|r|r <;>
          cases b <;> simp_all [f,fold]
      simpa [character] using con t z)
    exact congrArg Prod.snd e

theorem rows_of_direction {n} (a : Cube (n+1) → Int) (ha : CubeWitness (n+1) a)
    (d : Cube (n+1)) (hd : d ≠ origin (n+1))
    (t : Int) (count : pairSum (n+1) (fun p => atMag 1 (a p)) d = t) (small : t ≤ 10) :
    ∃ f, FoldRows n t f := by
  obtain ⟨f,rows⟩ := direction_rows a ha d hd t count
  exact ⟨f,rows,fun b => by have h := rows.doubles b; omega⟩

abbrev Rows (n : Nat) (f : Bool → Cube n → Int) := FoldRows n 10 f

theorem rows_of_ten {n} (a : Cube (n+1) → Int) (ha : CubeWitness (n+1) a)
    (d : Cube (n+1)) (hd : d ≠ origin (n+1))
    (ten : pairSum (n+1) (fun p => atMag 1 (a p)) d = 10) :
    ∃ f, Rows n f := rows_of_direction a ha d hd 10 ten (by decide)

private def outside (k x w : Int) := if x = k then 0 else w

private def cut {n f} (u : @OddNormal n f) (r : Cube n → Int) (t : Cube n) :=
  outside u.sign (character n t u.axis) (atMag 2 (r t))

def Constant {n f} (u : @OddNormal n f) (r : Cube n → Int) :=
  ∀ t, r t ≠ 0 → character n t u.axis = u.sign

private theorem large_cut {n t f} (rows : FoldRows n t f) (b : Bool) (u : OddNormal (f false))
    (nc : ¬ Constant u (f b)) : 4 ≤ total n (cut u (f b)) := by
  have hk := u.isSign
  have opp : -u.sign = 1 ∨ -u.sign = -1 := by omega
  have eq (t) : max (slice n (f b) u.axis (-u.sign) t) (-(slice n (f b) u.axis (-u.sign) t)) =
      2 * cut u (f b) t := by
    by_cases hit : character n t u.axis = u.sign
    · have miss : character n t u.axis ≠ -u.sign := by omega
      simp [cut,outside,slice,miss,hit]; omega
    · have hs := character_sign n t u.axis
      have ho : character n t u.axis = -u.sign := by omega
      have ev : f b t % 2 = 0 := by
        apply Classical.byContradiction; intro h
        exact hit (u.constant t (by rwa [←rows.common b t]))
      simp only [slice,if_pos ho,cut,outside,if_neg hit]
      rcases rows.values b t with (h|h|h)|(h|h) <;> simp [atMag,h] at ev ⊢ <;> decide
  have hm : mass n (slice n (f b) u.axis (-u.sign)) = 2*total n (cut u (f b)) := by
    rw [←total_mul]; exact congrArg (total n) (funext eq)
  apply Classical.byContradiction; intro small
  have hz := small_slice_zero n (f b) (fun x => signs_of_square _ (rows.flat b x)) u.axis
    (-u.sign) opp (by omega)
  apply nc; intro t nonzero
  have hs := character_sign n t u.axis
  by_cases eq : character n t u.axis = u.sign
  · exact eq
  · have opp' : character n t u.axis = -u.sign := by omega
    exact (nonzero (by simpa [slice,opp'] using hz t)).elim

/-- Every branch which meets the opposite side of an odd-support normal
has at least four doubled positions on that side. -/
theorem four_doubles_opposite {n t f} (rows : FoldRows n t f) (b : Bool) (u : OddNormal (f false))
    (nc : ¬∀ v, f b v ≠ 0 → character n v u.axis = u.sign) :
    4 ≤ total n (fun v => if character n v u.axis = u.sign then 0 else atMag 2 (f b v)) :=
  large_cut rows b u nc

private theorem two_cuts (k l x y w : Int) (hk : k=1 ∨ k= -1) (hl : l=1 ∨ l= -1)
    (hx : x=1 ∨ x= -1) (hy : y=1 ∨ y= -1) (hw : 0 ≤ w) :
    outside k x w + outside l y w + outside (k*l) (x*y) w ≤ 2*w := by
  rcases hk with h|h <;> rcases hl with j|j <;> rcases hx with p|p <;> rcases hy with q|q <;>
    simp [outside,h,j,p,q] <;> omega

private theorem dependent_of_five {n t f} (rows : FoldRows n t f) (b : Bool)
    (u v : OddNormal (f false)) (hu : ¬Constant u (f b)) (hv : ¬Constant v (f b)) :
    Constant (u.product v) (f b) := by
    apply Classical.byContradiction; intro nc
    have first := large_cut rows b u hu
    have second := large_cut rows b v hv
    have third := large_cut rows b (u.product v) nc
    have bound : total n (fun t => cut u (f b) t + cut v (f b) t + cut (u.product v) (f b) t) ≤
        total n (fun t => 2 * atMag 2 (f b t)) := by
      apply total_mono; intro t
      simp only [cut,OddNormal.product,character_xor]
      apply two_cuts _ _ _ _ _ u.isSign v.isSign (character_sign _ _ _) (character_sign _ _ _)
      unfold atMag; split <;> decide
    rw [total_add,total_add,total_mul] at bound
    have h := rows.atMostFive b; unfold countMag at h; omega

def DependentCuts {n} (f : Bool → Cube n → Int) : Prop :=
  ∀ b (u v : OddNormal (f false)), ¬ Constant u (f b) → ¬ Constant v (f b) →
    Constant (u.product v) (f b)

private theorem product_constant_iff {n f} (dep : @DependentCuts n f) (b : Bool)
    (u v : OddNormal (f false)) :
    Constant (u.product v) (f b) ↔ (Constant u (f b) ↔ Constant v (f b)) := by
  refine ⟨?_,?_⟩
  case refine_2 =>
    intro same
    by_cases hu : Constant u (f b)
    · intro t ht; change character n t (vxor n u.axis v.axis) = u.sign * v.sign
      rw [character_xor,hu t ht,(same.mp hu) t ht]
    · exact dep b u v hu (fun h => hu (same.mpr h))
  intro p
  constructor
  all_goals
    intro h t ht
    have e := p t ht
    change character n t (vxor n u.axis v.axis) = u.sign*v.sign at e
    rw [character_xor] at e
    have a := h t ht
    rcases u.isSign with h|h <;> rcases v.isSign with k|k <;>
      simp_all <;> omega

private noncomputable def active {n f} (u : @OddNormal n f) (r : Cube n → Int) : Bool :=
  open Classical in decide (¬ Constant u r)

private theorem active_prod {n f} (dep : @DependentCuts n f) (b : Bool) (u v : OddNormal (f false)) :
    active (u.product v) (f b) = (active u (f b) ^^ active v (f b)) := by
  classical
  simp only [active,product_constant_iff dep b]
  by_cases hu : Constant u (f b) <;> by_cases hv : Constant v (f b) <;> simp [hu,hv]

private def bx (a b : Bool × Bool) := (a.1 ^^ b.1, a.2 ^^ b.2)

private theorem three_signatures : ∀ a b c : Bool × Bool,
    a ≠ (false,false) → b ≠ (false,false) → c ≠ (false,false) →
    a ≠ b → b ≠ c → a ≠ c → bx a b = c := by
  rintro ⟨a,b⟩ ⟨c,d⟩ ⟨e,f⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> simp [bx]

/-- The odd support has affine codimension at most two. -/
theorem no_three_of_dependent {n t f} (rows : DirectionRows n t f) (dep : DependentCuts f) (u v w : OddNormal (f false))
    (hu : u.axis ≠ origin n) (hv : v.axis ≠ origin n) (hw : w.axis ≠ origin n)
    (huv : u.axis ≠ v.axis) (hvw : v.axis ≠ w.axis) (huw : u.axis ≠ w.axis) :
    (u.product v).axis = w.axis := by
  let sig := fun (u : OddNormal (f false)) => (active u (f false), active u (f true))
  have prod (u v) : sig (u.product v) = bx (sig u) (sig v) := by
    simp only [sig,bx,active_prod dep]
  have zero (u : OddNormal (f false)) (h : sig u = (false,false)) : u.axis = origin n := by
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    simp [sig,active] at h₁ h₂
    apply rows.full u.axis u.sign; intro t nz
    rcases nz with a|b
    · exact h₁ t a
    · exact h₂ t b
  have eq (u v : OddNormal (f false)) (h : sig u = sig v) : u.axis = v.axis := by
    apply (xor_origin_iff _ _ _).mp
    apply zero (u.product v)
    rw [prod,h]
    obtain ⟨x,y⟩ := sig v; cases x <;> cases y <;> rfl
  apply eq
  rw [prod]; apply three_signatures _ _ _ (fun h => hu (zero u h)) (fun h => hv (zero v h))
    (fun h => hw (zero w h)) (fun h => huv (eq u v h)) (fun h => hvw (eq v w h))
    (fun h => huw (eq u w h))

theorem fold_no_three_normals {n t f} (rows : FoldRows n t f) (u v w : OddNormal (f false))
    (hu : u.axis ≠ origin n) (hv : v.axis ≠ origin n) (hw : w.axis ≠ origin n)
    (huv : u.axis ≠ v.axis) (hvw : v.axis ≠ w.axis) (huw : u.axis ≠ w.axis) :
    (u.product v).axis = w.axis :=
  no_three_of_dependent rows.toDirectionRows (dependent_of_five rows) u v w hu hv hw huv hvw huw

theorem no_three_normals {n f} (rows : Rows n f) (u v w : OddNormal (f false))
    (hu : u.axis ≠ origin n) (hv : v.axis ≠ origin n) (hw : w.axis ≠ origin n)
    (huv : u.axis ≠ v.axis) (hvw : v.axis ≠ w.axis) (huw : u.axis ≠ w.axis) :
    (u.product v).axis = w.axis := fold_no_three_normals rows u v w hu hv hw huv hvw huw

set_option maxRecDepth 16384 in
theorem flat_odd_moments14 (g : Cube 14 → Int) (flat : Flat64 14 g) (m : Nat)
    (hm : m ∈ Terminal.monomials 14 3) :
    total 14 (fun t => (g t % 2) * monomial 14 m t) % 2 = 0 := by
  have masks : (Terminal.monomials 14 3).all (fun s => maskDegree 14 s ≤ 3) = true := by decide
  have hd : maskDegree 14 m ≤ 3 := by simpa using List.all_eq_true.mp masks m hm
  -- Subtracting an even origin spike changes every Walsh value by eight.
  let z := fun t => g t - spike 14 8 t
  have dz (x : Cube 14) : walsh 14 z x % 16 = 0 := by
    change walsh 14 (fun t => g t - spike 14 8 t) x % 16 = 0
    rw [walsh_sub,walsh_spike]
    rcases signs_of_square _ (flat x) with hk|hk <;> rw [hk] <;> decide
  have hz := restricted_divisibility 14 m 4 z (by omega) dz
  have h0 : total 14 (fun t => z t * monomial 14 m t) % 2 = 0 := by
    have cases' : maskDegree 14 m = 0 ∨ maskDegree 14 m = 1 ∨
        maskDegree 14 m = 2 ∨ maskDegree 14 m = 3 := by omega
    rcases cases' with h|h|h|h <;> rw [h] at hz <;> omega
  rw [← h0]; apply sum_parity; intro t
  have ev : spike 14 8 t % 2 = 0 := by
    by_cases eq : t = origin 14
    · rw [eq,spike_origin]; decide
    · rw [spike_off _ _ _ eq]; decide
  have zz : z t % 2 = g t % 2 := by dsimp [z]; omega
  rw [Int.mul_emod (g t % 2),Int.mul_emod (z t),zz,Int.emod_emod]

/-- Binary, cubic-moment weight-44 sets with affine codimension at most two
in dimension fourteen are covered by the two rank-twelve representatives. -/
def Catalogue44 : Prop :=
  ∀ s : Cube 14 → Int, (∀ t, s t = 0 ∨ s t = 1) →
    (∀ m ∈ Terminal.monomials 14 3, total 14 (fun t => s t * monomial 14 m t) % 2 = 0) →
    total 14 s = 44 →
    (∀ u v w : OddNormal s, u.axis ≠ origin 14 → v.axis ≠ origin 14 → w.axis ≠ origin 14 →
      u.axis ≠ v.axis → v.axis ≠ w.axis → u.axis ≠ w.axis → (u.product v).axis = w.axis) →
    RealizesIntermediate .joined44 2 s ∨ RealizesIntermediate .projected44 2 s

private def ofParity {n a} (u : @OddNormal n (fun t => a t % 2)) : OddNormal a :=
  ⟨u.axis,u.sign,u.isSign,fun t ht => u.constant t (by simpa using ht)⟩

private theorem excludes {m k a} (h : @RealizesIntermediate m k (fun t => a t % 2))
    (flat : Flat64 _ a) : False := by
  obtain ⟨c,eq⟩ := h
  exact Intermediate.excludes_in_coordinates m k c a 64 (fun t => by simpa using eq t) flat

theorem direction_ne_ten (cat : Catalogue44) (a : Cube 15 → Int) (ha : CubeWitness 15 a)
    (d : Cube 15) (hd : d ≠ origin 15) :
    pairSum 15 (fun t => atMag 1 (a t)) d ≠ 10 := by
  intro ten
  obtain ⟨f,rows⟩ := rows_of_ten (n:=14) a ha d hd ten
  let s := fun t => f false t % 2
  have one (t) : s t = 0 ∨ s t = 1 := by dsimp [s]; omega
  obtain h|h := cat s one (flat_odd_moments14 _ (rows.flat false)) rows.weight
    (fun u v w hu hv hw huv hvw huw => no_three_normals rows (ofParity u) (ofParity v) (ofParity w)
      hu hv hw huv hvw huw)
  all_goals exact excludes h (rows.flat false)

end Walsh64.CapTen
