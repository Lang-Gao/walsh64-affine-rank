import Walsh64.OddRankDifferences
import Walsh64.PlaneFold

namespace Walsh64.OddRankDifferences

open PlaneCoordinates (xorC)

private theorem xor_partner {n} (a b d : Cube n) :
    vxor n a b = d ↔ b = vxor n a d := by
  constructor
  · intro h; rw [←h,xor_twice]
  · intro h; rw [h,xor_twice]

private theorem shifted_count {n} (xs : List (Cube n)) (p d : Cube n) :
    (xs.map (vxor n p)).count d = xs.count (vxor n d p) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.count_cons,ih,beq_iff_eq,xor_partner,xorC n p d]

private theorem one_count {n} (xs : List (Cube n)) (nd : xs.Nodup) (q : Cube n) :
    xs.count q = if q ∈ xs then 1 else 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    by_cases h : x=q
    · subst x; simp [List.count_eq_zero_of_not_mem fresh]
    · simp [List.count_cons,h,Ne.symm h,ih tail]

private theorem add_target {n} (xs ys : List (Cube n)) (p d : Cube n) (fresh : p ∉ ys) :
    xs.countP (fun x => decide (vxor n d x ∈ p::ys)) =
    xs.countP (fun x => decide (vxor n d x ∈ ys)) + xs.count (vxor n d p) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.countP_cons,ih,List.countP_cons,List.count_cons]
    by_cases h : vxor n d x = p
    · have e := (xor_partner d x p).mp h
      simp only [List.mem_cons,decide_eq_true_eq,beq_iff_eq,h,fresh,e,xor_twice,true_or,↓reduceIte] <;> omega
    · have e := mt (xor_partner d x p).mpr h
      simp only [List.mem_cons,decide_eq_true_eq,beq_iff_eq,h,e,false_or,↓reduceIte] <;> omega

private theorem count_ordered {n} (xs : List (Cube n)) (nd : xs.Nodup)
    (d : Cube n) (hd : d ≠ origin n) :
    xs.countP (fun x => decide (vxor n d x ∈ xs)) = 2*(directionsOf xs).count d := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have diff : vxor n d p ≠ p := by
      intro h
      have e := (xor_partner p d p).mp ((xorC n p d).trans h)
      exact hd (e.trans ((xor_origin_iff n p p).mpr rfl))
    rw [List.countP_cons,add_target xs xs p d fresh,ih tail]
    simp only [List.mem_cons,diff,false_or,decide_eq_true_eq,directionsOf,List.count_append,shifted_count]
    rw [one_count xs tail]
    split <;> omega

private theorem corr_flags (n) (p q : Cube n → Bool) (d : Cube n) :
    corr n (fun t => if p t then 1 else 0) (fun t => if q t then 1 else 0) d =
      ((cubeList n).countP (fun x => q (vxor n x d) && p x) : Int) := by
  induction n with
  | zero => cases d; cases hp : p () <;> cases hq : q () <;> simp [cubeList,corr,vxor,hp,hq]
  | succ n ih =>
    obtain ⟨b,d⟩ := d
    cases b <;> simp only [corr,cubeList,List.countP_append,List.countP_map,
      Function.comp_def,Int.natCast_add,vxor,Bool.not_true,Bool.not_false,
      Bool.false_xor,Bool.true_xor,ih]

/-- Equality between the spectral pair sum and the unordered pair count of the odd support. -/
theorem pair_count {n} (g : Cube n → Int) (d : Cube n) (hd : d ≠ origin n) :
    pairSum n (fun t => g t%2) d = ((directionsOf (foldOddSupport g)).count d : Int) := by
  let pred := fun t => decide (g t%2=1)
  have rep : (fun t => if pred t then (1:Int) else 0) = (fun t => g t%2) := by
    funext t; by_cases h : g t%2=1
    · simp [pred,h]
    · have z : g t%2=0 := by omega
      simp [pred,z]
  have cor := corr_flags n pred pred d
  rw [rep,corr_double n _ d hd] at cor
  have folded : (foldOddSupport g).countP (fun t => pred (vxor n t d)) =
      (cubeList n).countP (fun t => pred (vxor n t d) && pred t) := List.countP_filter
  rw [←folded] at cor
  have keys : (foldOddSupport g).countP (fun t => pred (vxor n t d)) =
      (foldOddSupport g).countP (fun t => decide (vxor n d t ∈ foldOddSupport g)) := by
    apply List.countP_congr
    intro t _
    simp [pred,mem_foldOddSupport,xorC n t d]
  have nd : (foldOddSupport g).Nodup := (cube_nodup n).filter _
  rw [keys,count_ordered (foldOddSupport g) nd d hd] at cor
  omega

end Walsh64.OddRankDifferences