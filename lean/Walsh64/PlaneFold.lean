import Walsh64.FourOutsidePlane

namespace Walsh64

/-- A spectrum obtained by dividing a nonzero dual slice by two. -/
structure PlaneFoldRow (n : Nat) (f : Cube n → Int) : Prop where
  flat : ∀ x, walsh n f x = 4 ∨ walsh n f x = -4
  values : ∀ t, signedOrZero (f t) ∨ doubled (f t)

/-- The quotient is by the two leading frequency directions of the inner
hyperplane. The support of the union is exactly the projection of that
inner support; the three odd-support indicators add to zero modulo two. -/
structure PlaneFoldRows (n : Nat) (inner : Cube (n+2) → Int) (g h j : Cube n → Int) : Prop where
  first : PlaneFoldRow n g
  second : PlaneFoldRow n h
  third : PlaneFoldRow n j
  parity : ∀ t, (g t % 2 + h t % 2 + j t % 2) % 2 = 0
  cover : ∀ t, (∃ a b : Bool, inner (a,b,t) ≠ 0) ↔ g t ≠ 0 ∨ h t ≠ 0 ∨ j t ≠ 0

private def planeRaw {n} (f : Cube (n+2) → Int) (a b : Bool) : Cube n → Int :=
  fold n (fold (n+1) f a) b

private theorem planeRaw_transform {n} (f : Cube (n+2) → Int) (a b) (y : Cube n) :
    walsh n (planeRaw f a b) y = walsh (n+2) f (a,b,y) := by
  rw [planeRaw,walsh_fold,walsh_fold]

private theorem spike_eq_if (n) (c : Int) (t : Cube n) :
    spike n c t = if t = origin n then c else 0 := by
  by_cases h : t = origin n
  · subst t; simp [spike_origin]
  · simp [h,spike_off n c t h]

private theorem twice_walsh (n) (f : Cube n → Int) (x : Cube n) :
    walsh n (fun t => 2*f t) x = 2*walsh n f x := by
  have e : (fun t => 2*f t) = (fun t => f t + f t) := by funext t; omega
  rw [e,walsh_add]; omega

private theorem magnitude_shape (z : Int) (h : z.natAbs ≤ 2) : signedOrZero z ∨ doubled z := by
  cases z with
  | ofNat m =>
    change m ≤ 2 at h
    have cases : m=0 ∨ m=1 ∨ m=2 := by omega
    rcases cases with rfl|rfl|rfl <;> unfold signedOrZero doubled <;> decide
  | negSucc m => change m+1 ≤ 2 at h; unfold signedOrZero doubled; omega

/-- Input order is (outer hyperplane, plane bit 1, plane bit 2, quotient).
The exterior has four coefficients +2 above the origin of the quotient.
Flatness alone forces the zero/balanced slice and the three flat rows.
No transform or rank assumption on an individual inner slice is needed. -/
theorem plane_fold_of_normalized {n} (f : Cube (n+3) → Int) (hf : Flat64 (n+3) f)
    (single : ∀ t : Cube (n+2), signedOrZero (f (false,t)))
    (outside : ∀ a b (t : Cube n), f (true,a,b,t) = if t = origin n then 2 else 0) :
    ∃ g h j, PlaneFoldRows n (fun t => f (false,t)) g h j := by
  let inner : Cube (n+2) → Int := fun t => f (false,t)
  let outer : Cube (n+2) → Int := fun t => f (true,t)
  have outWalsh (a b : Bool) (y : Cube n) :
      walsh (n+2) outer (a,b,y) = if a || b then 0 else 8 := by
    have fn (u v : Bool) : (fun t : Cube n => outer (u,v,t)) = spike n 2 := by
      funext t; rw [spike_eq_if]; exact outside u v t
    cases a <;> cases b <;> simp only [walsh,fn,walsh_spike,Bool.false_eq_true,↓reduceIte] <;> decide
  have toggle (a b : Bool) (y : Cube n) :=
    toggle8 (walsh (n+2) inner (a,b,y)) (walsh (n+2) outer (a,b,y))
      (signs_of_square _ (hf (false,a,b,y))) (signs_of_square _ (hf (true,a,b,y)))
  have balanced (t : Cube n) : inner (false,false,t) + inner (false,true,t) +
      inner (true,false,t) + inner (true,true,t) = 0 := by
    have h := walsh_injective n (planeRaw inner false false) (fun _ => 0) (fun y => by
      rw [planeRaw_transform,walsh_zero]; have h := toggle false false y
      rw [outWalsh] at h; change (_ = 0 ∧ (8 = (8:Int) ∨ 8 = (-8:Int))) ∨ ((8:Int) = 0 ∧ _) at h; omega) t
    simp only [planeRaw,fold,Bool.false_eq_true,↓reduceIte] at h; omega
  let half := fun a b t => planeRaw inner a b t / 2
  have scalar (a b : Bool) (t : Cube n) : planeRaw inner a b t = 2 * half a b t := by
    have h := balanced t
    cases a <;> cases b <;> simp only [half,planeRaw,fold,Bool.false_eq_true,↓reduceIte] <;> omega
  have flat (a b : Bool) (hb : (a || b) = true) (y : Cube n) :
      walsh n (half a b) y = 4 ∨ walsh n (half a b) y = -4 := by
    have h := toggle a b y
    rw [outWalsh,hb] at h
    have e := planeRaw_transform inner a b y
    rw [show planeRaw inner a b = _ from funext (scalar a b),twice_walsh] at e
    change (_ = 0 ∧ ((0:Int) = 8 ∨ 0 = (-8:Int))) ∨ ((0:Int) = 0 ∧ _) at h
    omega
  have shape (t : Cube n) := balanced_plane_fiber
      (inner (false,false,t)) (inner (false,true,t)) (inner (true,false,t)) (inner (true,true,t))
      (single _) (single _) (single _) (single _) (balanced t)
  have rep (t : Cube n) :
      let a := inner (false,false,t)
      let b := inner (false,true,t)
      let c := inner (true,false,t)
      let d := inner (true,true,t)
      half true false t = (a+b-c-d)/2 ∧ half false true t = (a-b+c-d)/2 ∧
        half true true t = (a-b-c+d)/2 := by
    simp only [half,planeRaw,fold,Bool.false_eq_true,↓reduceIte]; omega
  have localFacts (t : Cube n) :
      ((half true false t = 0 ∧ half false true t = 0 ∧ half true true t = 0) ↔
        (inner (false,false,t) = 0 ∧ inner (false,true,t) = 0 ∧ inner (true,false,t) = 0 ∧
          inner (true,true,t) = 0)) ∧
      (half true false t % 2 + half false true t % 2 + half true true t % 2) % 2 = 0 ∧
      ((half true false t).natAbs ≤ 2 ∧ (half false true t).natAbs ≤ 2 ∧ (half true true t).natAbs ≤ 2) := by
    obtain ⟨g,h,j⟩ := rep t; rw [g,h,j]
    obtain ⟨zero,odd,patterns⟩ := shape t
    refine ⟨zero,odd,?_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at patterns
    omega
  refine ⟨half true false,half false true,half true true,
    ⟨flat _ _ rfl,fun t => magnitude_shape _ (localFacts t).2.2.1⟩,
    ⟨flat _ _ rfl,fun t => magnitude_shape _ (localFacts t).2.2.2.1⟩,
    ⟨flat _ _ rfl,fun t => magnitude_shape _ (localFacts t).2.2.2.2⟩,
    fun t => (localFacts t).2.1,?_⟩
  intro t
  have hz := (localFacts t).1
  change (∃ a b, inner (a,b,t) ≠ 0) ↔ _
  simp only [Bool.exists_bool] 
  omega

/-- A full inner support projects to a full union of the three folded
supports, since any affine normal of the union lifts with two zero bits. -/
theorem PlaneFoldRows.union_full {n inner g h j} (rows : PlaneFoldRows n inner g h j)
    (full : FullAffine (n+2) inner) (y : Cube n) (k : Int)
    (constant : ∀ t, g t ≠ 0 ∨ h t ≠ 0 ∨ j t ≠ 0 → character n t y = k) : y = origin n := by
  have e := full (false,false,y) k (by
    intro ⟨a,b,t⟩ present
    have covered := (rows.cover t).mp ⟨a,b,present⟩
    simpa [character] using constant t covered)
  exact congrArg (fun v : Cube (n+2) => v.2.2) e

/-- Lists in cube order for the odd and doubled frequencies of a folded row.
All these lists contain distinct cube points. -/
def foldOddSupport {n} (f : Cube n → Int) := (cubeList n).filter (fun t => decide (f t % 2 = 1))
def foldDoubleSupport {n} (f : Cube n → Int) := (cubeList n).filter (fun t => decide (f t = 2 ∨ f t = -2))
def foldSupport {n} (f : Cube n → Int) := (cubeList n).filter (fun t => decide (f t ≠ 0))

theorem mem_foldOddSupport {n} (f : Cube n → Int) (t) :
    t ∈ foldOddSupport f ↔ f t % 2 = 1 := by simp [foldOddSupport,cube_mem]
theorem mem_foldDoubleSupport {n} (f : Cube n → Int) (t) :
    t ∈ foldDoubleSupport f ↔ doubled (f t) := by simp [foldDoubleSupport,cube_mem,doubled]
theorem mem_foldSupport {n} (f : Cube n → Int) (t) :
    t ∈ foldSupport f ↔ f t ≠ 0 := by simp [foldSupport,cube_mem]

theorem PlaneFoldRow.energy_counts {n} {f : Cube n → Int} (row : PlaneFoldRow n f) :
    countMag n 1 f + 4*countMag n 2 f = 16 := by
  have e := flat_energy n f 16 (fun y => by rcases row.flat y with h|h <;> rw [h] <;> decide)
  rw [energy_sum] at e
  unfold countMag
  rw [← total_mul,← total_add,← e]; apply congrArg (total n); funext t
  rcases row.values t with (v|v|v)|(v|v) <;> simp [v,atMag]

/-- Parseval gives the exact finite-set lengths, including the all-doubles
and all-singletons cases. -/
theorem PlaneFoldRow.lengths {n} {f : Cube n → Int} (row : PlaneFoldRow n f) :
    (foldOddSupport f).length + 4*(foldDoubleSupport f).length = 16 ∧
    (foldSupport f).length = (foldOddSupport f).length + (foldDoubleSupport f).length := by
  let op := fun t => decide (f t % 2 = 1)
  let dp := fun t => decide (f t = 2 ∨ f t = -2)
  let sp := fun t => decide (f t ≠ 0)
  let flag := fun (p : Cube n → Bool) t => if p t then (1:Int) else 0
  have o (t) : flag op t = atMag 1 (f t) := by
    rcases row.values t with (v|v|v)|(v|v) <;> simp [flag,op,v,atMag]
  have d (t) : flag dp t = atMag 2 (f t) := by simp [flag,dp,atMag]
  have s (t) : flag sp t = flag op t + flag dp t := by
    rcases row.values t with (v|v|v)|(v|v) <;> simp [flag,op,dp,sp,v]
  have count (p : Cube n → Bool) : total n (flag p) = (((cubeList n).filter p).length : Int) := by
    simpa only [List.countP_eq_length_filter] using count_flags_list n p
  have co := count op; have cd := count dp; have cs := count sp
  rw [funext s,total_add,co,cd] at cs
  rw [funext o] at co; rw [funext d] at cd
  have e := row.energy_counts
  unfold countMag at e
  rw [co,cd] at e
  change ((cubeList n).filter op).length + 4*((cubeList n).filter dp).length = 16 ∧
    ((cubeList n).filter sp).length = ((cubeList n).filter op).length + ((cubeList n).filter dp).length
  omega

/-- The odd support of each folded row is the symmetric difference of the
other two. Integer modulo two includes the value -1 correctly. -/
theorem PlaneFoldRows.odd_symmetric_difference {n inner g h j} (rows : PlaneFoldRows n inner g h j)
    (t : Cube n) : t ∈ foldOddSupport g ↔
    ((t ∈ foldOddSupport h ∧ t ∉ foldOddSupport j) ∨
      (t ∉ foldOddSupport h ∧ t ∈ foldOddSupport j)) := by
  simp only [mem_foldOddSupport]
  have e := rows.parity t; omega

/-- The number of common odd points of the second and third rows. -/
theorem PlaneFoldRows.odd_overlap {n inner g h j} (rows : PlaneFoldRows n inner g h j) :
    2 * ((foldOddSupport h).filter (fun t => decide (j t % 2 = 1))).length +
      (foldOddSupport g).length = (foldOddSupport h).length + (foldOddSupport j).length := by
  have count (xs : List (Cube n)) :
      2 * ((xs.filter (fun t => decide (h t % 2 = 1))).filter (fun t => decide (j t % 2 = 1))).length +
        (xs.filter (fun t => decide (g t % 2 = 1))).length =
        (xs.filter (fun t => decide (h t % 2 = 1))).length + (xs.filter (fun t => decide (j t % 2 = 1))).length := by
    induction xs with
    | nil => rfl
    | cons t xs ih =>
      have e := rows.parity t
      by_cases a : g t % 2 = 1 <;> by_cases b : h t % 2 = 1 <;> by_cases c : j t % 2 = 1 <;>
        simp only [List.filter_cons,decide_eq_true_eq,a,b,c,↓reduceIte,List.length_cons] <;> omega
  exact count (cubeList n)

end Walsh64
