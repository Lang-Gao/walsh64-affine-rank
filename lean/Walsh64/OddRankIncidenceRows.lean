import Walsh64.OddRankDifferences

namespace Walsh64.OddRankIncidenceRows

open PlaneRank OddRankDifferences

def rel {n} (B : List (Cube n)) (x d : Cube n) : Bool :=
  decide (d ∈ B.map (vxor n x))

/-- Every occupied translate direction outside the old basis differences,
listed once using the ambient cube enumeration. -/
def Y {n} (B T : List (Cube n)) : List (Cube n) :=
  (cubeList n).filter (fun d => decide (d ∉ directionsOf B) && T.any (fun x => rel B x d))

theorem Y_nodup {n} (B T : List (Cube n)) : (Y B T).Nodup := (cube_nodup n).filter _

theorem Y_mem {n} (B T : List (Cube n)) (d : Cube n) :
    d ∈ Y B T ↔ d ∉ directionsOf B ∧ ∃ x ∈ T, d ∈ B.map (vxor n x) := by
  simp [Y,rel,cube_mem]

theorem mass_row {n} {B T : List (Cube n)} (nd : B.Nodup) (ind : hRank B = B.length)
    (x : Cube n) (hx : x∈T) (outside : x∉B) :
    B.length - 3 ≤ (Y B T).countP (rel B x) := by
  let old := fun p => decide (vxor n x p ∈ directionsOf B)
  let new := B.filter (fun p => !old p)
  have split := (List.filter_append_perm old B).length_eq
  simp only [List.length_append] at split
  change (B.filter old).length + new.length = B.length at split
  have gone := old_overlap nd ind x outside
  rw [List.countP_eq_length_filter] at gone
  change (B.filter old).length ≤ 3 at gone
  have nd' : (new.map (vxor n x)).Nodup := by
    apply List.pairwise_map.mpr
    exact (nd.filter _).imp (fun {a b} h eq => h (by simpa only [xor_twice] using congrArg (vxor n x) eq))
  have le := length_bound (new.map (vxor n x)) ((Y B T).filter (rel B x)) nd' (by
    intro d hd
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hd
    have mem := List.mem_filter.mp hp
    have hit : vxor n x p ∈ B.map (vxor n x) := List.mem_map.mpr ⟨p,mem.1,rfl⟩
    apply List.mem_filter.mpr
    exact ⟨(Y_mem _ _ _).mpr ⟨by simpa [old] using mem.2, x,hx,hit⟩,by simpa [rel] using hit⟩)
  rw [List.countP_eq_length_filter]; rw [List.length_map] at le
  omega

theorem collision_row {n} {B T : List (Cube n)} (nd : B.Nodup) (ind : hRank B = B.length)
    (x z : Cube n) (ne : x≠z) :
    (Y B T).countP (fun d => rel B x d && rel B z d) ≤ 2 := by
  let test := fun p => decide (vxor n x p ∈ B.map (vxor n z))
  let seen := (Y B T).filter (fun d => rel B x d && rel B z d)
  have nd' : seen.Nodup := (Y_nodup _ _).filter _
  have le := length_bound seen ((B.filter test).map (vxor n x)) nd' (by
    intro d hd
    obtain ⟨hx,hz⟩ : d ∈ B.map (vxor n x) ∧ d ∈ B.map (vxor n z) := by
      simpa [rel] using (List.mem_filter.mp hd).2
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    exact List.mem_map.mpr ⟨p,List.mem_filter.mpr ⟨hp,by simpa [test] using hz⟩,rfl⟩)
  have bound := new_overlap nd ind x z ne
  rw [List.countP_eq_length_filter] at bound ⊢
  rw [List.length_map] at le
  exact Nat.le_trans le bound

end Walsh64.OddRankIncidenceRows
