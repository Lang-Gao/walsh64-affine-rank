import Walsh64.SpanQuotient

namespace Walsh64.WeightTwentyEightRank

open PlaneRank

-- The linear map on homogeneous vectors which translates the affine slice.
private def shift {n} (flag : Bool) (q x : Cube n) : Cube n :=
  if flag then vxor n q x else x

private theorem shift_cons {n} (flag i j : Bool) (q x : Cube n) :
    @shift (n+1) flag (i,q) (j,x) = (if flag then i ^^ j else j, shift flag q x) := by
  cases flag <;> rfl

private theorem shift_linear (n) (i j : Bool) (q x y : Cube n) :
    shift (i ^^ j) q (vxor n x y) = vxor n (shift i q x) (shift j q y) := by
  induction n with
  | zero => cases q; cases x; cases y; rfl
  | succ n ih =>
    obtain ⟨a,q⟩ := q
    obtain ⟨b,x⟩ := x
    obtain ⟨c,y⟩ := y
    simp only [vxor, shift_cons]
    apply Prod.ext
    · cases i <;> cases j <;> cases a <;> cases b <;> cases c <;> rfl
    · exact ih q x y

/-- Translating an affine point set to any origin and taking ordinary
rank costs at most its homogeneous rank. -/
theorem translated_rank {k} (labels : List (Cube k)) (b : Cube k) :
    rank (labels.map (vxor k b)) ≤ hRank labels := by
  let F : Cube (k+1) → Cube k := fun z => shift z.1 b z.2
  have lin (u v : Cube (k+1)) : F (vxor (k+1) u v) = vxor k (F u) (F v) :=
    shift_linear k _ _ _ _ _
  have le := rank_image_le F rfl lin (labels.map lift)
  simpa [List.map_map, Function.comp_def, F, lift, shift, hRank] using le

/-- If one coset has been singled out, the other quotient labels may
be bounded by their own affine homogeneous rank. -/
theorem hRank_project {n} (U xs : List (Cube n)) (anchor : Cube n)
    (labels : List (Cube (SpanQuotient.normals U).length))
    (cover : ∀ t ∈ xs, SpanQuotient.proj U t = SpanQuotient.proj U anchor ∨
      SpanQuotient.proj U t ∈ labels) :
    hRank xs ≤ rank U + 1 + hRank labels := by
  let diffs := xs.map (vxor n anchor)
  let k := (SpanQuotient.normals U).length
  let proj := SpanQuotient.proj U
  have inner := coset_hRank_le xs (diffs ++ U) anchor (fun t ht =>
    InSpan.point (List.mem_append_left U (List.mem_map.mpr ⟨t,ht,rfl⟩)))
  have budget := SpanQuotient.rank_bound U diffs
  have image : rank (diffs.map proj) ≤ rank (labels.map (vxor k (proj anchor))) := by
    apply rank_mono
    intro p hp
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hv
    change InSpan _ (SpanQuotient.proj U (vxor n anchor t))
    rw [SpanQuotient.linear]
    rcases cover t ht with same | other
    · rw [same,(xor_origin_iff _ _ _).mpr rfl]
      exact .zero
    · exact .point (List.mem_map.mpr ⟨_,other,rfl⟩)
  have bound := translated_rank labels (proj anchor)
  change rank (labels.map (vxor k (proj anchor))) ≤ hRank labels at bound
  change rank (diffs ++ U) ≤ rank U + rank (diffs.map proj) at budget
  omega

end Walsh64.WeightTwentyEightRank
