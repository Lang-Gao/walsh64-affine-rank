import Walsh64.CapMiddle
import Walsh64.VisibleRank

namespace Walsh64.PairedSpectrum

open PlaneRank

abbrev Pair (n : Nat) := Cube n × Cube n

/-- An outer coset decomposition into actual pairs. Signed pair values
are scaled by four; all kernel terms contribute to the arbitrary base. -/
structure Model (n k : Nat) where
  pairs : List (Pair n)
  site : Pair n → Cube k
  value : Cube n → Pair n → Int
  base : Cube n → Int
  vals : ∀ a e, e ∈ pairs → value a e = 0 ∨ value a e = 1 ∨ value a e = -1
  visible : ∀ e, e ∈ pairs → ∃ a, value a e ≠ 0
  flat : ∀ a x, base a + 4*(pairs.map (fun e => value a e * character k (site e) x)).sum = 8 ∨
    base a + 4*(pairs.map (fun e => value a e * character k (site e) x)).sum = -8

private theorem block_distinct {n} (ps : List (Pair n))
    (nd : (ps.flatMap (fun e => [e.1,e.2])).Nodup) (e : Pair n) (he : e ∈ ps) : e.1 ≠ e.2 := by
  induction ps with
  | nil => contradiction
  | cons h ps ih =>
    rw [List.flatMap_cons] at nd
    obtain ⟨here,tail,_⟩ := List.pairwise_append.mp nd
    rcases List.mem_cons.mp he with rfl|hm
    · exact fun eq => (List.nodup_cons.mp here).1 (by simp [eq])
    · exact ih tail hm

private theorem row_sum {n} (f : Cube n → Int) (values : ∀ t, signedOrZero (f t) ∨ doubled (f t))
    (y : Cube n) : walsh n f y =
      ((foldOddSupport f).map (fun t => f t * character n t y)).sum +
      ((foldDoubleSupport f).map (fun t => f t * character n t y)).sum := by
  rw [walsh_expansion]
  have general (xs : List (Cube n)) :
      (xs.map (fun t => f t * character n t y)).sum =
      ((xs.filter (fun t => decide (f t % 2 = 1))).map (fun t => f t * character n t y)).sum +
      ((xs.filter (fun t => decide (f t = 2 ∨ f t = -2))).map (fun t => f t * character n t y)).sum := by
    induction xs with
    | nil => rfl
    | cons t ts ih =>
      simp only [Bool.decide_or] at ih
      rcases values t with (e|e|e)|(e|e) <;> simp [List.filter_cons,e] <;> omega
  exact general _

/-- Construct the paired spectrum directly from an amplitude-eight row
and any linear map killing its odd positions. Inner doubles are included
in the base. Each nonzero fiber of doubled positions is paired in place. -/
theorem actual {n k} {f : Cube n → Int} (flat : Flat64 n f)
    (values : ∀ t, signedOrZero (f t) ∨ doubled (f t))
    (proj : Cube n → Cube k) (linear : ∀ t w, proj (vxor n t w) = vxor k (proj t) (proj w))
    (single : ∀ t, f t%2 = 1 → proj t = origin k) (odd : ∃ t, f t%2 = 1) :
    ∃ m : Model n k, 2*m.pairs.length ≤ (foldDoubleSupport f).length ∧
      rank ((foldDoubleSupport f).map proj) ≤ rank (m.pairs.map m.site) := by
  obtain ⟨inside,ps,perm,inner,matched⟩ := CapMiddle.pair_outer_fibers proj (foldDoubleSupport f)
    (CapMiddle.folded_outer_even flat values proj linear single odd)
  let site := fun e : Pair n => proj e.1
  let term := fun (a : Cube n) (t : Cube n) => f t * character n t a
  let value := fun (a : Cube n) (e : Pair n) => (term a e.1 + term a e.2)/4
  let base := fun a => ((foldOddSupport f ++ inside).map (term a)).sum
  have nd := perm.nodup_iff.mp ((cube_nodup n).filter _)
  have tailnd := (List.pairwise_append.mp nd).2.1
  have belong (e : Pair n) (he : e ∈ ps) : e.1 ∈ foldDoubleSupport f ∧ e.2 ∈ foldDoubleSupport f := by
    constructor <;> apply perm.mem_iff.mpr <;> apply List.mem_append_right <;>
      apply List.mem_flatMap.mpr <;> exact ⟨e,he,by simp⟩
  have data (e : Pair n) (he : e ∈ ps) : doubled (f e.1) ∧ doubled (f e.2) := by
    have points := belong e he
    exact ⟨(mem_foldDoubleSupport _ _).mp points.1,(mem_foldDoubleSupport _ _).mp points.2⟩
  have factors (a) (e : Pair n) (he : e ∈ ps) :
      term a e.1 + term a e.2 = 4*value a e ∧
      (value a e = 0 ∨ value a e = 1 ∨ value a e = -1) := by
    obtain ⟨l,r⟩ := data e he
    rcases l with l|l <;> rcases r with r|r <;>
      rcases character_sign n e.1 a with h|h <;> rcases character_sign n e.2 a with j|j <;>
      simp [value,term,l,r,h,j]
  have visible (e : Pair n) (he : e ∈ ps) : ∃ a, value a e ≠ 0 := by
    obtain ⟨l,r⟩ := data e he
    by_cases same : f e.1 = f e.2
    · refine ⟨origin n,?_⟩; rcases r with r|r <;> simp [value,term,char_at_origin,same,r]
    · obtain ⟨a,ha⟩ := separates n e.1 e.2 (block_distinct ps tailnd e he)
      refine ⟨a,?_⟩
      rcases l with l|l <;> rcases r with r|r <;>
        rcases character_sign n e.1 a with h|h <;> rcases character_sign n e.2 a with j|j <;>
        simp_all [value,term]
  have spectrum (a x) :
      (base a + 4*(ps.map (fun e => value a e * character k (site e) x)).sum = 8) ∨
      (base a + 4*(ps.map (fun e => value a e * character k (site e) x)).sum = -8) := by
    obtain ⟨z,dual⟩ := CapMiddle.pull_character proj linear x
    have reindex (t) : term (vxor n a z) t = term a t * character k (proj t) x := by
      simp only [term,character_xor,dual,Int.mul_assoc]
    have fixed (xs : List (Cube n)) (h : ∀ t ∈ xs, proj t = origin k) :
        xs.map (term (vxor n a z)) = xs.map (term a) := by
      apply List.map_congr_left; intro t ht; rw [reindex,h t ht,char_zero,Int.mul_one]
    have step (e : Pair n) (he : e ∈ ps) :
        term (vxor n a z) e.1 + term (vxor n a z) e.2 = 4*(value a e * character k (site e) x) := by
      rw [reindex,reindex,← (matched e he).1,← Int.add_mul,(factors a e he).1,Int.mul_assoc]
    have paired (ts : List (Pair n)) (incl : ∀ e ∈ ts, e ∈ ps) :
        ((ts.flatMap (fun e => [e.1,e.2])).map (term (vxor n a z))).sum =
        4*(ts.map (fun e => value a e * character k (site e) x)).sum := by
      induction ts with
      | nil => rfl
      | cons e ts ih =>
        have h := step e (incl e (by simp))
        have tail := ih (fun t ht => incl t (by simp [ht]))
        simp only [List.flatMap_cons,List.cons_append,List.nil_append,List.map_cons,List.sum_cons,Int.mul_add]
        omega
    have w := row_sum f values (vxor n a z)
    change walsh n f (vxor n a z) = ((foldOddSupport f).map (term (vxor n a z))).sum +
      ((foldDoubleSupport f).map (term (vxor n a z))).sum at w
    rw [fixed (foldOddSupport f) (fun t ht => single _ ((mem_foldOddSupport _ _).mp ht)),
      perm_sum (perm.map _),List.map_append,sum_append,fixed inside inner,paired ps (fun _ h => h)] at w
    have v := signs_of_square _ (flat (vxor n a z))
    rw [w] at v
    simp only [base,List.map_append,sum_append]
    omega
  refine ⟨⟨ps,site,value,base,fun a e he => (factors a e he).2,visible,spectrum⟩,?_,?_⟩
  · have len := perm.length_eq
    have dbl (ts : List (Pair n)) : (ts.flatMap (fun e => [e.1,e.2])).length = 2*ts.length := by
      induction ts with
      | nil => rfl
      | cons e ts ih => simp only [List.flatMap_cons,List.length_append,List.length_cons,List.length_nil] at *; omega
    rw [List.length_append,dbl] at len
    change 2*ps.length ≤ _; omega
  · apply rank_mono
    intro v hv
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hv
    rcases List.mem_append.mp (perm.mem_iff.mp ht) with h|h
    · rw [inner t h]; exact .zero
    · obtain ⟨e,he,inpair⟩ := List.mem_flatMap.mp h
      have there : InSpan (ps.map site) (proj e.1) := .point (List.mem_map.mpr ⟨e,he,rfl⟩)
      simp only [List.mem_cons,List.not_mem_nil,or_false] at inpair
      rcases inpair with rfl|rfl
      · exact there
      · exact (matched e he).1 ▸ there

/-- Apply the visible-pair rank bound on the homogeneous lift of an
actual row. Rank four or above costs at least two extra pairs. -/
theorem outer_budget {n} {f : Cube n → Int} (flat : Flat64 n f)
    (values : ∀ t, signedOrZero (f t) ∨ doubled (f t)) (odd : ∃ t, f t%2 = 1) :
    CapMiddle.outerRank (foldOddSupport f) (foldDoubleSupport f) ≤ 3 ∨
    2*(CapMiddle.outerRank (foldOddSupport f) (foldDoubleSupport f) + 2) ≤
      (foldDoubleSupport f).length := by
  let U := (foldOddSupport f).map lift
  have val : ∀ t, signedOrZero (CapMiddle.liftRow f t) ∨ doubled (CapMiddle.liftRow f t) := by
    rintro ⟨b,t⟩; cases b
    · exact .inl (.inl rfl)
    · exact values t
  have ones (v) (h : CapMiddle.liftRow f v % 2 = 1) : SpanQuotient.proj U v = origin _ := by
    apply (SpanQuotient.kernel U v).2
    obtain ⟨b,t⟩ := v; cases b
    · simp [CapMiddle.liftRow] at h
    · exact .point (List.mem_map.mpr ⟨t,(mem_foldOddSupport f t).2 h,rfl⟩)
  obtain ⟨w,hw⟩ := odd
  obtain ⟨m,len,bound⟩ := actual (CapMiddle.liftRow_flat flat) val (SpanQuotient.proj U) (SpanQuotient.linear U)
    ones ⟨(true,w),hw⟩
  have v := VisibleRank.visible_rank m.pairs m.site m.base m.value m.vals m.visible m.flat
  rw [CapMiddle.liftRow_doubles,List.length_map] at len
  rw [CapMiddle.liftRow_doubles] at bound
  change CapMiddle.outerRank (foldOddSupport f) (foldDoubleSupport f) ≤ _ at bound
  omega

end Walsh64.PairedSpectrum
