import Walsh64.OddRankPack
import Walsh64.OddRankCounting
import Walsh64.OddRankIncidenceRows
import Walsh64.OddRankPairCount

namespace Walsh64.OddRankDifferences

open PlaneRank OddRankIncidenceRows

/-- For each weight under consideration, excess homogeneous rank forces an
occupied nonzero direction with at most seven unordered pairs. -/
theorem small_direction {n} (g : Cube n → Int) (w : Nat)
    (sector : w=32 ∨ w=36 ∨ w=40 ∨ w=44 ∨ w=48)
    (wt : CapHigh.oddWeight g = w) (big : w/4+1 < hRank (foldOddSupport g)) :
    ∃ d, d ≠ origin n ∧ 0 < pairSum n (fun t => g t%2) d ∧
      pairSum n (fun t => g t%2) d < 8 := by
  let D := foldOddSupport g
  have ndD : D.Nodup := (cube_nodup n).filter _
  have ds : D.length=w := by
    have h := odd_length g
    change (D.length : Int) = _ at h
    omega
  let b := w/4+2
  obtain ⟨B,T,perm,lb,rb⟩ := choose_basis D b (by
    change w/4+2 ≤ hRank (foldOddSupport g)
    omega)
  have split := perm.nodup_iff.mp ndD
  obtain ⟨ndB,ndT,dis⟩ := List.pairwise_append.mp split
  have insideB (p) (hp:p∈B) : p∈D := perm.mem_iff.mpr (List.mem_append_left _ hp)
  have insideT (p) (hp:p∈T) : p∈D := perm.mem_iff.mpr (List.mem_append_right _ hp)
  have indep : hRank B = B.length := rb.trans lb.symm
  let U := directionsOf B ++ Y B T
  have ndU : U.Nodup := List.pairwise_append.mpr
    ⟨directions_nodup ndB indep,Y_nodup B T,by
      intro a ha d hd e
      exact ((Y_mem B T d).mp hd).1 (e ▸ ha)⟩
  have good (d) (hd:d∈U) : d∈directionsOf D := by
    rcases List.mem_append.mp hd with old|new
    · obtain ⟨p,hp,q,hq,ne,rfl⟩ := direction_pair ndB old
      exact pair_direction (insideB _ hp) (insideB _ hq) ne
    · obtain ⟨_,x,hx,hit⟩ := (Y_mem B T d).mp new
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hit
      exact pair_direction (insideT _ hx) (insideB _ hp) (Ne.symm (dis p hp x hx))
  apply Classical.byContradiction
  intro no
  have min (d) (hd:d∈U) : 8 ≤ (directionsOf D).count d := by
    have member := good d hd
    obtain ⟨u,_,v,_,ne,eq⟩ := direction_pair ndD member
    have dn : d≠origin n := fun e => ne ((xor_origin_iff n u v).mp (eq.trans e))
    have pos := List.count_pos_iff.mpr member
    have val := pair_count g d dn
    change pairSum n (fun t => g t%2) d = ((directionsOf D).count d : Int) at val
    have lower : ¬pairSum n (fun t => g t%2) d < 8 := fun h => no ⟨d,dn,by omega,h⟩
    omega
  have budget := multiplicity_budget (directionsOf D) U 8 ndU min
  have blen := double_length B
  rw [lb] at blen
  have dlen := double_length D
  rw [ds] at dlen
  have lengths := perm.length_eq
  rw [List.length_append,ds,lb] at lengths
  apply OddRankCounting.small_direction_incidence (n:=w) (b:=b) sector rfl T (Y B T) (rel B) ndT (by omega)
  · intro x hx
    rw [←lb]
    exact mass_row ndB indep x hx (fun mem => dis x mem x hx rfl)
  · intro x _ z _ ne
    exact collision_row ndB indep x z ne
  · simp only [U,List.length_append] at budget
    omega

end Walsh64.OddRankDifferences
