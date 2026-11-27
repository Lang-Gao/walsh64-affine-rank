import Walsh64.PlaneFold

namespace Walsh64

/-- Homogeneous frequencies of odd terms and doubled terms, each with
unit sign. The doubled coefficients are divided by two in the list. -/
def rowSingles {n} (f : Cube n → Int) : List (Cube (n+1) × Int) :=
  (foldOddSupport f).map (fun t => ((true,t),f t))

def rowDoubles {n} (f : Cube n → Int) : List (Cube (n+1) × Int) :=
  (foldDoubleSupport f).map (fun t => ((true,t),f t / 2))

def signedEval {n} (xs : List (Cube n × Int)) (x : Cube n) : Int :=
  (xs.map (fun e => e.2 * character n e.1 x)).sum

theorem row_support_perm {n f} (row : PlaneFoldRow n f) :
    ((foldOddSupport f) ++ (foldDoubleSupport f)).Perm (foldSupport f) := by
  let odd := fun t => decide (f t % 2 = 1)
  have hp := List.filter_append_perm odd (foldSupport f)
  have eq1 : (foldSupport f).filter odd = foldOddSupport f := by
    unfold foldSupport foldOddSupport; rw [List.filter_filter]
    apply congrArg (fun p => List.filter p (cubeList n)); funext t
    rcases row.values t with (v|v|v)|(v|v) <;> simp [odd,v]
  have eq2 : (foldSupport f).filter (fun t => !odd t) = foldDoubleSupport f := by
    unfold foldSupport foldDoubleSupport; rw [List.filter_filter]
    apply congrArg (fun p => List.filter p (cubeList n)); funext t
    rcases row.values t with (v|v|v)|(v|v) <;> simp [odd,v]
  rwa [eq1,eq2] at hp

theorem row_homogeneous_perm {n f} (row : PlaneFoldRow n f) :
    (((rowSingles f ++ rowDoubles f).map Prod.fst)).Perm
      ((foldSupport f).map (fun t : Cube n => ((true,t) : Cube (n+1)))) := by
  have h := (row_support_perm row).map (fun t : Cube n => ((true,t) : Cube (n+1)))
  simpa [rowSingles,rowDoubles,List.map_map,Function.comp_def] using h

theorem row_entry_signs {n f} (row : PlaneFoldRow n f) :
    (∀ e ∈ rowSingles f, e.2=1 ∨ e.2= -1) ∧ (∀ e ∈ rowDoubles f, e.2=1 ∨ e.2= -1) := by
  constructor
  · intro e he; obtain ⟨t,ht,rfl⟩ := List.mem_map.mp he
    have ho := (mem_foldOddSupport f t).mp ht
    rcases row.values t with (v|v|v)|(v|v) <;> simp [v] at ho ⊢
  · intro e he; obtain ⟨t,ht,rfl⟩ := List.mem_map.mp he
    rcases (mem_foldDoubleSupport f t).mp ht with v|v <;> simp [v]

private theorem neg_map_sum {α} (xs : List α) (v : α → Int) :
    (xs.map (fun t => -(v t))).sum = -(xs.map v).sum := by
  induction xs with
  | nil => rfl
  | cons t xs ih => simp only [List.map_cons,List.sum_cons,ih]; omega

/-- Adding the first homogeneous bit chooses whether the whole Walsh
sum is negated. This gives flatness on all characters of the lifted space. -/
theorem row_homogeneous_walsh {n f} (row : PlaneFoldRow n f) (b : Bool) (x : Cube n) :
    signedEval (rowSingles f) (b,x) + 2*signedEval (rowDoubles f) (b,x) =
      if b then -(walsh n f x) else walsh n f x := by
  let val := fun t : Cube n => character (n+1) (true,t) (b,x)
  have split (xs : List (Cube n)) :
      ((xs.filter (fun t => decide (f t % 2 = 1))).map (fun t => f t * val t)).sum +
      2*((xs.filter (fun t => decide (f t = 2 ∨ f t = -2))).map (fun t => (f t / 2) * val t)).sum =
      (xs.map (fun t => f t * val t)).sum := by
    induction xs with
    | nil => rfl
    | cons t xs ih =>
      simp only [Bool.decide_or] at ih
      rcases row.values t with (v|v|v)|(v|v) <;>
        simp [List.filter_cons,v] <;> omega
  have h := split (cubeList n)
  simp only [rowSingles,rowDoubles,signedEval,foldOddSupport,foldDoubleSupport,
    List.map_map,Function.comp_def]
  rw [h,walsh_expansion]
  cases b <;> simp [val,character,Int.mul_neg,neg_map_sum]

/-- Homogeneous positions of the signed lists remain distinct across both lists. -/
theorem row_position_nodup {n f} (row : PlaneFoldRow n f) :
    ((rowSingles f ++ rowDoubles f).map Prod.fst).Nodup := by
  apply (row_homogeneous_perm row).symm.nodup
  have inject (xs : List (Cube n)) (nd : xs.Nodup) :
      (xs.map (fun t : Cube n => ((true,t) : Cube (n+1)))).Nodup := by
    induction xs with
    | nil => simp
    | cons t ts ih =>
      rw [List.map_cons,List.nodup_cons]
      refine ⟨?_,ih (List.nodup_cons.mp nd).2⟩
      intro ht
      obtain ⟨s,hs,e⟩ := List.mem_map.mp ht
      have same : s = t := congrArg Prod.snd e
      exact (List.nodup_cons.mp nd).1 (same ▸ hs)
  exact inject _ ((cube_nodup n).filter _)

/-- The two signed lists contain all homogeneous support points exactly
once, have the required weighted length, and represent the original flat
row on every homogeneous character. -/
theorem row_spectrum_data {n f} (row : PlaneFoldRow n f) :
    (∀ e ∈ rowSingles f, e.2=1 ∨ e.2= -1) ∧
    (∀ e ∈ rowDoubles f, e.2=1 ∨ e.2= -1) ∧
    (rowSingles f).length + 4*(rowDoubles f).length = 16 ∧
    (∀ y, signedEval (rowSingles f) y + 2*signedEval (rowDoubles f) y = 4 ∨
      signedEval (rowSingles f) y + 2*signedEval (rowDoubles f) y = -4) ∧
    (((rowSingles f ++ rowDoubles f).map Prod.fst)).Perm
      ((foldSupport f).map (fun t : Cube n => ((true,t) : Cube (n+1)))) := by
  refine ⟨(row_entry_signs row).1,(row_entry_signs row).2,?_,?_,row_homogeneous_perm row⟩
  · simpa only [rowSingles,rowDoubles,List.length_map] using row.lengths.1
  · intro ⟨b,x⟩; rw [row_homogeneous_walsh row]; have h := row.flat x; cases b <;> simp only [Bool.false_eq_true,↓reduceIte] <;> omega

end Walsh64
