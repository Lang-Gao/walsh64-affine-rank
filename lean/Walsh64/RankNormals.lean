import Walsh64.CapMiddle
import Walsh64.CapTwelveDirection

namespace Walsh64.RankNormals
open PlaneRank

theorem proper_normal {n} (xs : List (Cube n)) (z : Cube n) (hz : z ∈ xs)
    (small : hRank xs < n+1) :
    ∃ u : Cube n, u ≠ origin n ∧ ∀ t ∈ xs, character n t u = character n z u := by
  apply Classical.byContradiction
  intro no
  have top := full_hRank xs (fun e => by simp [e] at hz)
    (fun y k on => Classical.byContradiction (fun ne =>
      no ⟨y,ne,fun t ht => (on t ht).trans (on z hz).symm⟩))
  omega

theorem flipped {n} {u : Cube n} (hu : u ≠ origin n) (z : Cube n) :
    ∃ p, character n p u ≠ character n z u := by
  have sym (k) (p y : Cube k) : character k p y = character k y p := by
    induction k with
    | zero => rfl
    | succ k ih =>
      obtain ⟨a,p⟩ := p; obtain ⟨b,y⟩ := y
      cases a <;> cases b <;> simp [character,ih p y]
  by_cases pos : character n z u = 1
  · obtain ⟨p,hp⟩ := separates n u (origin n) hu
    rw [sym n u p,char_zero] at hp
    exact ⟨p,pos ▸ hp⟩
  · exact ⟨origin n,fun e => pos (e.symm.trans (char_zero n u))⟩

/-- Adjoin a point across each of the first two normal hyperplanes.
Each point raises homogeneous rank by at most one. A third proper normal
then exists, and its values on the two adjoined points certify independence. -/
theorem three_normals {n} (s : Cube n → Int) (z : Cube n) (hz : z ∈ foldOddSupport s)
    (small : hRank (foldOddSupport s) + 2 < n+1) :
    ∃ u v w : OddNormal s, u.axis ≠ origin n ∧ v.axis ≠ origin n ∧ w.axis ≠ origin n ∧
      u.axis ≠ v.axis ∧ v.axis ≠ w.axis ∧ u.axis ≠ w.axis ∧ (u.product v).axis ≠ w.axis := by
  let xs := foldOddSupport s
  change z ∈ xs at hz
  change hRank xs + 2 < n+1 at small
  obtain ⟨a,ha,ca⟩ := proper_normal xs z hz (by omega)
  obtain ⟨p,hp⟩ := flipped ha z
  have rp : hRank (p::xs) ≤ 1 + hRank xs := hRank_adjoin [p] xs
  obtain ⟨b,hb,cb⟩ := proper_normal (p::xs) z (List.mem_cons_of_mem _ hz) (by omega)
  obtain ⟨q,hq⟩ := flipped hb z
  have rq : hRank (q::p::xs) ≤ 2 + hRank xs := hRank_adjoin [q,p] xs
  obtain ⟨c,hc,cc⟩ := proper_normal (q::p::xs) z
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)) (by omega)
  let mk (y : Cube n) (on : ∀ t ∈ xs, character n t y = character n z y) : OddNormal s :=
    ⟨y,character n z y,character_sign n z y,fun t ht => on t ((mem_foldOddSupport s t).mpr (by omega))⟩
  have bp := cb p (by simp)
  have cp := cc p (by simp)
  have cq := cc q (by simp)
  refine ⟨mk a ca,mk b (fun t ht => cb t (by simp [ht])),
    mk c (fun t ht => cc t (by simp [ht])),ha,hb,hc,?_,?_,?_,?_⟩
  · exact fun (e : a=b) => hp (e ▸ bp)
  · exact fun (e : b=c) => hq (e ▸ cq)
  · exact fun (e : a=c) => hp (e ▸ cp)
  · intro (e : vxor n a b = c)
    rw [←e,character_xor,character_xor,bp] at cp
    rcases character_sign n z b with h|h <;> simp [h] at cp <;> exact hp cp

/-- The conventional catalogue upper bound of eleven on affine dimension
supplies the normal formulation used to exclude a twelve-pair direction. -/
theorem catalogue40_of_rank (rankBound : CapMiddle.CubicRankBound 40 12) : CapTwelve.Catalogue40 := by
  intro s binary moments wt dep
  have nonempty : ∃ z, s z = 1 := by
    apply Classical.byContradiction
    intro no
    have zero : s = fun _ => 0 := funext fun t => (binary t).resolve_right (fun eq => no ⟨t,eq⟩)
    rw [zero,total_zero] at wt
    contradiction
  obtain ⟨z,hz⟩ := nonempty
  have bound := rankBound s binary moments wt
  obtain ⟨u,v,w,hu,hv,hw,huv,hvw,huw,indep⟩ := three_normals s z
    ((mem_foldOddSupport _ _).mpr (by simp [hz])) (by omega)
  exact indep (dep u v w hu hv hw huv hvw huw)

end Walsh64.RankNormals
