import Walsh64.OddRankPairCount
import Walsh64.OddRankPack
import Walsh64.OddRankLift

namespace Walsh64.PairProjection

open OddRankDifferences

private def supportFlag {n} (f : Cube n → Int) := fun t => atMag 1 (f t)

private theorem flag_eq {n} {f : Cube n → Int} (signed : ∀ t, signedOrZero (f t)) :
    supportFlag f = fun t => f t%2 := by
  funext t
  rcases signed t with h|h|h <;> simp [supportFlag,atMag,h]

private theorem cube_size (n) : (cubeList n).length=2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [cubeList,ih,Nat.pow_succ]; omega

private theorem unused {n} (large : 15≤n) (f : Cube (n+1) → Int) (hf : CubeWitness (n+1) f) :
    ∃ d, d ≠ origin (n+1) ∧ pairSum (n+1) (supportFlag f) d=0 := by
  let S := foldOddSupport f
  have size : S.length=64 := by
    have h := odd_length f
    have e := congrArg (total (n+1)) (flag_eq hf.2.1)
    change countMag (n+1) 1 f = CapHigh.oddWeight f at e
    have m := hf.2.2.1
    change ((S.length:Int)) = _ at h
    omega
  have len := double_length S
  rw [size] at len
  apply Classical.byContradiction
  intro no
  have sub (x) (_ : x ∈ cubeList (n+1)) : x ∈ origin (n+1)::directionsOf S := by
    by_cases hz : x=origin (n+1)
    · simp [hz]
    · apply List.mem_cons_of_mem
      apply Classical.byContradiction
      intro miss
      apply no
      refine ⟨x,hz,?_⟩
      rw [flag_eq hf.2.1,pair_count f x hz]
      change ((directionsOf S).count x : Int) = 0
      simp [List.count_eq_zero.mpr miss]
  have bound := length_bound _ _ (cube_nodup _) sub
  rw [cube_size,List.length_cons] at bound
  have pow : 2^16 ≤ 2^(n+1) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

private theorem step {n} (large : 15≤n) (f : Cube (n+1) → Int) (hf : CubeWitness (n+1) f)
    (d : Cube (n+1)) (hd : d ≠ origin (n+1)) (pos : 0 < pairSum (n+1) (supportFlag f) d) :
    ∃ g : Cube n → Int, ∃ e, CubeWitness n g ∧ e ≠ origin n ∧
      pairSum (n+1) (supportFlag f) d ≤ pairSum n (supportFlag g) e := by
  obtain ⟨a,an,az⟩ := unused large f hf
  let c := chooseAxis n a an
  let v := fun t => f (c.pos t)
  have hv := frame_witness c f hf
  have zero : pairSum (n+1) (supportFlag v) (headDir n)=0 := by
    have h := frame_pairs c (supportFlag f) (headDir n) (head_nonzero n)
    rw [frame_head,az] at h
    exact h
  have noD : OddRankLift.doubles v = [] := by
    have len := OddRankLift.doubles_length v
    rw [←flag_eq hv.2.1,zero] at len
    exact List.length_eq_zero_iff.mp (by omega)
  have noPairs (t) : v (false,t)=0 ∨ v (true,t)=0 := by
    have bad : t ∉ OddRankLift.doubles v := by simp [noD]
    simp only [OddRankLift.doubles,List.mem_filter,cube_mem,true_and,decide_eq_true_eq] at bad
    rcases hv.2.1 (false,t) with h|h|h <;> rcases hv.2.1 (true,t) with j|j|j <;>
      simp_all [v]
  let g := fold n v false
  have hg : CubeWitness n g := collision_free_projection n v hv.1 hv.2.1 hv.2.2.2 noPairs
  obtain ⟨⟨b,e⟩,_,hde⟩ := List.mem_map.mp (c.perm.symm.mem_iff.mp (cube_mem _ d))
  have nz : (b,e) ≠ origin (n+1) := fun eq => hd (hde ▸ (frame_zero_iff c _).mpr eq)
  have orig : pairSum (n+1) (supportFlag v) (b,e) = pairSum (n+1) (supportFlag f) d := by
    have h := frame_pairs c (supportFlag f) (b,e) nz
    rwa [hde] at h
  have he : e ≠ origin n := by
    intro eq; subst e
    cases b with
    | false => exact nz rfl
    | true => change pairSum (n+1) (supportFlag v) (headDir n) = _ at orig; omega
  have eqg : (fun t => supportFlag v (false,t) + supportFlag v (true,t))=supportFlag g := by
    funext t
    rcases noPairs t with h|h <;> simp [g,fold,supportFlag,h,atMag]
  have add := lift_sum n (supportFlag v) e he
  rw [eqg] at add
  have non (j : Bool) : 0 ≤ pairSum (n+1) (supportFlag v) (j,e) := by
    rw [flag_eq hv.2.1,pair_count v (j,e) (fun eq => he (congrArg Prod.snd eq))]
    omega
  refine ⟨g,e,hg,he,?_⟩
  have lo := non false; have hi := non true
  cases b <;> omega

/-- Every used difference in a full-dimensional witness descends to a used
difference of at least the same multiplicity in a full 15-dimensional witness. -/
theorem to_fifteen {n} (large : 15≤n) (f : Cube n → Int) (hf : CubeWitness n f)
    (d : Cube n) (hd : d ≠ origin n) (used : 0 < pairSum n (fun t => atMag 1 (f t)) d) :
    ∃ g : Cube 15 → Int, ∃ e, CubeWitness 15 g ∧ e ≠ origin 15 ∧
      pairSum n (fun t => atMag 1 (f t)) d ≤ pairSum 15 (fun t => atMag 1 (g t)) e := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases big : 15≤n
    · obtain ⟨v,z,hv,hz,r⟩ := step big f hf d hd used
      obtain ⟨g,e,hg,he,h⟩ := ih big v hv z hz (Int.lt_of_lt_of_le used r)
      exact ⟨g,e,hg,he,Int.le_trans r h⟩
    · obtain rfl : n=14 := by omega
      exact ⟨f,d,hf,hd,Int.le_refl _⟩

theorem all_dimensions (cap : MultiplicityCap15) {n} (large : 15≤n)
    (f : Cube n → Int) (hf : CubeWitness n f) : PairCap n f := by
  intro d hd
  by_cases used : 0 < pairSum n (fun t => atMag 1 (f t)) d
  · obtain ⟨g,e,hg,he,h⟩ := to_fifteen large f hf d hd used
    exact Int.le_trans h (cap g hg e he)
  · omega

end Walsh64.PairProjection