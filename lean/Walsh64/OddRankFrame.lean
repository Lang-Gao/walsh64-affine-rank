import Walsh64.CapSixteen

namespace Walsh64.OddRankFrame

open PlaneRank

/-- Restoring the coordinate of a two-point fibre raises homogeneous
rank by at most one, even if the odd support does not span its cube. -/
theorem frame_rank {n d} (c : Axis n d) (g : Cube (n+1) → Int) :
    let f := fun v => g (c.pos v)
    let E := foldOddSupport (fold n f false)
    let P := (cubeList n).filter (fun t => decide (f (false,t)%2=1 ∧ f (true,t)%2=1))
    hRank (foldOddSupport g) ≤ 1 + hRank (P++E) := by
  dsimp only
  let f := fun v => g (c.pos v)
  let E := foldOddSupport (fold n f false)
  let P := (cubeList n).filter (fun t => decide (f (false,t)%2=1 ∧ f (true,t)%2=1))
  let xs := (P++E).map lift
  let L : Cube (n+1) → Cube (n+2) := fun v => (v.1,c.pos (false,v.2))
  let key : Cube (n+2) := (false,d)
  have lz : L (origin (n+1)) = origin (n+2) :=
    Prod.ext rfl ((frame_zero_iff c _).mpr rfl)
  have la (a b : Cube (n+1)) : L (vxor _ a b) = vxor _ (L a) (L b) := by
    obtain ⟨s,a⟩ := a
    obtain ⟨t,b⟩ := b
    exact Prod.ext rfl (CapSixteen.axis_add c (false,a) (false,b))
  have high := rank_image_le L lz la xs
  have low : hRank (foldOddSupport g) ≤ rank (key :: xs.map L) := by
    apply rank_mono
    intro v hv
    obtain ⟨p,mp,rfl⟩ := List.mem_map.mp hv
    obtain ⟨⟨b,t⟩,_,ep⟩ := List.mem_map.mp (c.perm.symm.mem_iff.mp (cube_mem _ p))
    subst p
    have hit : f (b,t)%2 = 1 := (mem_foldOddSupport _ _).mp mp
    have tag : t ∈ P ++ E := by
      by_cases both : f (false,t)%2=1 ∧ f (true,t)%2=1
      · exact List.mem_append_left _ (List.mem_filter.mpr ⟨cube_mem _ t,decide_eq_true both⟩)
      · apply List.mem_append_right
        apply (mem_foldOddSupport _ _).mpr
        change (f (false,t)+f (true,t))%2=1
        cases b <;> simp only at hit <;> omega
    have lt : lift t ∈ xs := List.mem_map.mpr ⟨t,tag,rfl⟩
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
  change hRank (foldOddSupport g) ≤ 1 + rank xs
  rw [rank_cons] at low
  split at low <;> omega

end Walsh64.OddRankFrame
