import Walsh64.VisibleRank
import Walsh64.PlaneCoordinates

namespace Walsh64.OddRankDifferences

open PlaneRank
open PlaneCoordinates (xorC xorA charSum xor0)

def directionsOf {n} : List (Cube n) → List (Cube n)
  | [] => []
  | x::xs => xs.map (vxor n x) ++ directionsOf xs

/-- Pick the required number of independent homogeneous columns and keep
the remaining points as an explicit complementary list. -/
theorem choose_basis {n} (xs : List (Cube n)) (k : Nat) (large : k ≤ hRank xs) :
    ∃ B T, xs.Perm (B++T) ∧ B.length = k ∧ hRank B = k := by
  classical
  induction xs generalizing k with
  | nil =>
    have z : k = 0 := Nat.le_zero.mp large
    exact ⟨[],[],.nil,z.symm,z.symm⟩
  | cons p xs ih =>
    by_cases enough : k ≤ hRank xs
    · obtain ⟨B,T,perm,len,ind⟩ := ih k enough
      exact ⟨B,p::T,(perm.cons p).trans List.perm_middle.symm,len,ind⟩
    · have step := rank_cons (lift p) (xs.map lift)
      change k ≤ rank (lift p :: xs.map lift) at large
      have fresh : ¬ InSpan (xs.map lift) (lift p) := by
        intro mem; rw [step,if_pos mem] at large; exact enough large
      rw [if_neg fresh] at step
      have num : k = hRank xs+1 := by change ¬ k ≤ rank (xs.map lift) at enough; unfold hRank; omega
      obtain ⟨B,T,perm,len,ind⟩ := ih _ (Nat.le_refl (hRank xs))
      have no : ¬ InSpan (B.map lift) (lift p) := by
        intro rel; apply fresh; exact span_of (fun v hv => by
          obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hv
          exact .point (List.mem_map.mpr ⟨b,perm.mem_iff.mpr (List.mem_append_left _ hb),rfl⟩)) rel
      refine ⟨p::B,T,perm.cons p,by simp [len,num],?_⟩
      change rank (lift p :: B.map lift) = k
      rw [rank_cons,if_neg no]; change hRank B + 1 = k; omega

private def triple {n} (a b c : Cube n) := vxor n a (vxor n b c)

private theorem contains_triple {n} {B : List (Cube n)} (ind : hRank B=B.length)
    {a b c u v w : Cube n} (ha : a∈B) (hb : b∈B) (hc : c∈B)
    (hu : u∈B) (hv : v∈B) (hw : w∈B) (ab : b≠a) (ac : c≠a)
    (eq : triple a b c = triple u v w) : a=u ∨ a=v ∨ a=w := by
  classical
  apply Classical.byContradiction; intro miss
  simp only [not_or] at miss
  let val := fun t : Cube n => if t=a then (-1:Int) else 1
  obtain ⟨y,hy⟩ := VisibleRank.interpolate B lift val ind (fun i => by dsimp [val]; split <;> simp)
  have e : vxor (n+1) (lift a) (vxor (n+1) (lift b) (lift c)) =
      vxor (n+1) (lift u) (vxor (n+1) (lift v) (lift w)) := congrArg lift eq
  have sign := congrArg (fun t => character (n+1) t y) e
  simp only [charSum,hy _ ha,hy _ hb,hy _ hc,hy _ hu,hy _ hv,hy _ hw] at sign
  simp [val,ab,ac,Ne.symm miss.1,Ne.symm miss.2.1,Ne.symm miss.2.2] at sign

private theorem contains_pair {n} {B : List (Cube n)} (ind : hRank B=B.length)
    {a b u v : Cube n} (ha : a∈B) (hb : b∈B) (hu : u∈B) (hv : v∈B)
    (ab : b≠a) (eq : vxor n a b = vxor n u v) : a=u ∨ a=v := by
  classical
  apply Classical.byContradiction; intro miss
  simp only [not_or] at miss
  let val := fun t : Cube n => if t=a then (-1:Int) else 1
  obtain ⟨y,hy⟩ := VisibleRank.interpolate B lift val ind (fun i => by dsimp [val]; split <;> simp)
  have e : vxor (n+1) (lift a) (lift b) = vxor (n+1) (lift u) (lift v) :=
    congrArg (fun t : Cube n => (false,t)) eq
  have sign := congrArg (fun t => character (n+1) t y) e
  simp only [charSum,hy _ ha,hy _ hb,hy _ hu,hy _ hv] at sign
  simp [val,ab,Ne.symm miss.1,Ne.symm miss.2] at sign

theorem direction_pair {n} {B : List (Cube n)} (nd : B.Nodup) {z} (hz : z ∈ directionsOf B) :
    ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ vxor n a b = z := by
  induction B with
  | nil => contradiction
  | cons p ps ih =>
    obtain ⟨no,tail⟩ := List.nodup_cons.mp nd
    rcases List.mem_append.mp hz with h|h
    · obtain ⟨q,hq,eq⟩ := List.mem_map.mp h
      exact ⟨p,by simp,q,by simp [hq],fun e => no (e ▸ hq),eq⟩
    · obtain ⟨a,ha,b,hb,ne,eq⟩ := ih tail h
      exact ⟨a,by simp [ha],b,by simp [hb],ne,eq⟩

theorem double_length {n} (B : List (Cube n)) :
    2*(directionsOf B).length = B.length*(B.length-1) := by
  induction B with
  | nil => rfl
  | cons p ps ih =>
    simp only [directionsOf,List.length_append,List.length_map,List.length_cons,Nat.add_sub_cancel]
    cases k : ps.length with
    | zero => rw [k] at ih; omega
    | succ m => rw [k] at ih; simp only [Nat.succ_sub_one] at ih
                simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one,Nat.succ_eq_add_one] at ih ⊢; omega

private theorem subset_ind {n} {B : List (Cube n)} {p} (ind : hRank (p::B) = (p::B).length) :
    hRank B = B.length := by
  have le := VisibleRank.rank_le_length (B.map lift)
  simp only [List.length_map] at le
  change rank (lift p::B.map lift) = B.length+1 at ind
  rewrite [rank_cons] at ind
  change rank (B.map lift)=B.length; split at ind <;> omega

theorem directions_nodup {n} {B : List (Cube n)} (nd : B.Nodup) (ind : hRank B = B.length) :
    (directionsOf B).Nodup := by
  induction B with
  | nil => simp [directionsOf]
  | cons p ps ih =>
    obtain ⟨no,tail⟩ := List.nodup_cons.mp nd
    apply List.pairwise_append.mpr
    refine ⟨?_,ih tail (subset_ind ind),?_⟩
    · apply List.pairwise_map.mpr
      exact tail.imp (fun {a b} hab eq => hab (by simpa only [xor_twice] using congrArg (vxor n p) eq))
    · intro a ha b hb eq
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ha
      obtain ⟨u,hu,v,hv,_,rel⟩ := direction_pair tail hb
      have dis := contains_pair ind (by simp : p∈p::ps) (by simp [hq]) (by simp [hu]) (by simp [hv])
        (fun e => no (e ▸ hq)) (eq.trans rel.symm)
      rcases dis with rfl|rfl <;> contradiction

private theorem from_old {n} {B : List (Cube n)} (nd : B.Nodup) {x p : Cube n}
    (outside : x ∉ B) (hp : p∈B) (hit : vxor n x p ∈ directionsOf B) :
    ∃ a ∈ B, ∃ b ∈ B, a ≠ p ∧ b ≠ p ∧ triple p a b = x := by
  obtain ⟨a,ha,b,hb,_,eq⟩ := direction_pair nd hit
  have rep : triple p a b = x := by unfold triple; rw [eq,xor_sandwich]
  have nA : a ≠ p := by
    rintro rfl; have bx : b=x := by simpa only [triple,xor_twice] using rep
    exact outside (bx ▸ hb)
  have nB : b ≠ p := by
    rintro rfl; have ax : a=x := by simpa only [triple,xor_sandwich] using rep
    exact outside (ax ▸ ha)
  exact ⟨a,ha,b,hb,nA,nB,rep⟩

/-- At most three points of x+B are previous differences of B. -/
theorem old_overlap {n} {B : List (Cube n)} (nd : B.Nodup) (ind : hRank B = B.length)
    (x : Cube n) (outside : x ∉ B) :
    B.countP (fun p => decide (vxor n x p ∈ directionsOf B)) ≤ 3 := by
  let ps := B.filter (fun p => decide (vxor n x p ∈ directionsOf B))
  have mem (p) : p∈ps ↔ p∈B ∧ vxor n x p ∈ directionsOf B := by simp [ps]
  rw [List.countP_eq_length_filter]
  change ps.length ≤ 3
  by_cases empty : ps=[]
  · simp [empty]
  · obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil ps empty
    obtain ⟨a,ha,b,hb,_,_,old⟩ := from_old nd outside ((mem p).mp hp).1 ((mem p).mp hp).2
    apply length_bound ps [p,a,b] (nd.filter _)
    intro t ht
    obtain ⟨c,hc,d,hd,nc,nd,other⟩ := from_old nd outside ((mem t).mp ht).1 ((mem t).mp ht).2
    have hit := contains_triple ind ((mem t).mp ht).1 hc hd ((mem p).mp hp).1 ha hb nc nd (other.trans old.symm)
    simpa using hit

private theorem collision_pair {n} {B : List (Cube n)} {x z p : Cube n} (ne : x≠z)
    (hit : vxor n x p ∈ B.map (vxor n z)) :
    ∃ q ∈ B, q ≠ p ∧ vxor n p q = vxor n x z := by
  obtain ⟨q,hq,eq⟩ := List.mem_map.mp hit
  have rep : vxor n p q = vxor n x z := by
    have h := congrArg (vxor n z) eq
    rw [xor_twice] at h
    rw [h,←xorA n z x p,xor_sandwich,xorC n z x]
  exact ⟨q,hq,fun e => ne ((xor_origin_iff n x z).mp (rep.symm.trans ((xor_origin_iff n p q).mpr e.symm))),rep⟩

/-- Translating an independent set by two distinct vectors gives at
most two common points. The count is indexed by the first copy. -/
theorem new_overlap {n} {B : List (Cube n)} (nd : B.Nodup) (ind : hRank B = B.length)
    (x z : Cube n) (ne : x≠z) :
    B.countP (fun p => decide (vxor n x p ∈ B.map (vxor n z))) ≤ 2 := by
  let ps := B.filter (fun p => decide (vxor n x p ∈ B.map (vxor n z)))
  have mem (p) : p∈ps ↔ p∈B ∧ vxor n x p ∈ B.map (vxor n z) := by simp [ps]
  rw [List.countP_eq_length_filter]; change ps.length ≤ 2
  by_cases empty : ps=[]
  · simp [empty]
  · obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil ps empty
    obtain ⟨a,ha,_,old⟩ := collision_pair ne ((mem p).mp hp).2
    apply length_bound ps [p,a] (nd.filter _)
    intro t ht
    obtain ⟨c,hc,nc,other⟩ := collision_pair ne ((mem t).mp ht).2
    have hit := contains_pair ind ((mem t).mp ht).1 hc ((mem p).mp hp).1 ha nc (other.trans old.symm)
    simpa using hit

end Walsh64.OddRankDifferences
