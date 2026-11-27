import Walsh64.RoundSeven
import Walsh64.RankNormals
import Walsh64.WeightTwentyEightEndpoint

namespace Walsh64.OddRankEndpoint

open PlaneRank CapMiddle

/-- The affine-rank estimate is needed only for actual integer rows of
Walsh magnitude eight, at these five odd weights. -/
def FlatOddRank : Prop :=
  ∀ {n} (c : Cube n → Int), Flat64 n c → ∀ w : Int, CapHigh.oddWeight c = w →
    (w=32 ∨ w=36 ∨ w=40 ∨ w=44 ∨ w=48) → (hRank (foldOddSupport c) : Int) ≤ w/4+1

private theorem rank_from_full {n c} (z : Cube n) (hz : z ∈ foldOddSupport c)
    (full : FullAffine n (fun p => c p % 2)) : n+1 ≤ hRank (foldOddSupport c) := by
  apply full_hRank _ (by intro e; simp [e] at hz)
  intro y k h
  apply full y k
  intro t odd
  change c t % 2 ≠ 0 at odd
  exact h t ((mem_foldOddSupport _ _).mpr (by omega))

private theorem dependent {n t f} (rows : CapTen.DirectionRows n t f) (small : t≤12) :
    CapTen.DependentCuts f := by
  intro b u v hu hv
  let cv (w : OddNormal (f false)) : OddNormal (f b) :=
    ⟨w.axis,w.sign,w.isSign,fun x odd => w.constant x (by rwa [←rows.common b x])⟩
  exact CapTwelve.two_cuts_dependent _ (rows.flat b) (rows.values b)
    (by have h := rows.doubles b; omega) (cv u) (cv v) hu hv

private theorem low_directions {t : Int} (hyp : FlatOddRank) (cases : t=10 ∨ t=12 ∨ t=14)
    (a : Cube 15 → Int) (ha : CubeWitness 15 a) (d : Cube 15) (hd : d ≠ origin 15)
    (count : pairSum 15 (fun p => atMag 1 (a p)) d = t) : False := by
  obtain ⟨f,rows⟩ := CapTen.direction_rows (n:=14) a ha d hd t count
  have odd := odd_of_weight rows (by omega)
  obtain ⟨z,hz⟩ := odd
  have mem := (mem_foldOddSupport _ _).mpr hz
  have h := hyp _ (rows.flat false) (64-2*t) rows.weight (by omega)
  rcases cases with rfl|rfl|rfl
  · obtain ⟨u,v,w,hu,hv,hw,uv,vw,uw,ind⟩ := RankNormals.three_normals (f false) z mem (by omega)
    exact ind (CapTen.no_three_of_dependent rows (dependent rows (by decide)) u v w hu hv hw uv vw uw)
  · obtain ⟨u,v,w,hu,hv,hw,uv,vw,uw,ind⟩ := RankNormals.three_normals (f false) z mem (by omega)
    exact ind (CapTen.no_three_of_dependent rows (dependent rows (by decide)) u v w hu hv hw uv vw uw)
  · have each (b : Bool) :
        outerRank (foldOddSupport (f false)) (foldDoubleSupport (f b)) ≤ 2 := by
      have bound := row_outer_budget (rows.flat b) (rows.values b) ⟨z,by rw [rows.common]; exact hz⟩
      rw [common_odd_list rows b] at bound
      have dbl := rows.doubles b
      rw [←doubles_length] at dbl
      omega
    have dims := joint_rank_bound rows ⟨z,hz⟩
    have ra := each false; have rb := each true
    omega

private theorem no_sixteen (hyp : FlatOddRank) (a : Cube 15 → Int) (ha : CubeWitness 15 a)
    (d : Cube 15) (hd : d ≠ origin 15) (count : pairSum 15 (fun p => atMag 1 (a p)) d = 16) : False := by
  obtain ⟨f,rows⟩ := CapTen.direction_rows (n:=14) a ha d hd 16 count
  obtain ⟨z,hz⟩ := odd_of_weight rows (by decide)
  let E := foldOddSupport (f false)
  let r := fun b => outerRank E (foldDoubleSupport (f b))
  have dim (b : Bool) : r b ≤ 2 ∨ (r b ≤ 3 ∧ hRank E ≤ 8) := by
    have odd : ∃ v, f b v%2 = 1 := ⟨z,by rw [rows.common]; exact hz⟩
    have len : (foldDoubleSupport (f b)).length = 8 := by
      have h := rows.doubles b; rw [←doubles_length] at h; omega
    have upper := row_outer_budget (rows.flat b) (rows.values b) odd
    rw [common_odd_list rows b,len] at upper
    by_cases small : r b ≤ 2
    · exact .inl small
    · have high := CapSixteen.eight_double_rank (f b) (rows.flat b) (rows.values b) odd len
          (by rw [common_odd_list rows b]; change 3 ≤ r b; omega)
      rw [common_odd_list rows b] at high
      change outerRank (foldOddSupport (f false)) (foldDoubleSupport (f b)) = 0 ∨ _ at upper
      refine .inr ⟨?_,high⟩
      change outerRank (foldOddSupport (f false)) (foldDoubleSupport (f b)) ≤ 3
      omega
  have high : 15 ≤ hRank E + r false + r true := joint_rank_bound rows ⟨z,hz⟩
  have h := hyp _ (rows.flat false) 32 rows.weight (by decide)
  change (hRank E : Int) ≤ _ at h
  obtain h0|h0 := dim false <;> obtain h1|h1 := dim true <;> omega

theorem cap_of_rank (hyp : FlatOddRank) : MultiplicityCap15 := by
  apply cap_iff_remaining_excluded.mpr
  intro a ha d hd bad
  rcases bad with h|h|h|h|h|h
  · obtain ⟨f,rows⟩ := CapTen.rows_of_direction (n:=14) a ha d hd 8 h (by decide)
    obtain ⟨z,hz⟩ := odd_of_weight rows.toDirectionRows (by decide)
    have lo := rank_from_full z ((mem_foldOddSupport _ _).mpr hz) (CapEight.odd_full (n:=11) rows (by decide))
    have hi := hyp _ (rows.flat false) 48 rows.weight (by decide)
    omega
  · exact low_directions hyp (.inl rfl) a ha d hd h
  · exact low_directions hyp (.inr (.inl rfl)) a ha d hd h
  · exact low_directions hyp (.inr (.inr rfl)) a ha d hd h
  · exact no_sixteen hyp a ha d hd h
  · exact WeightTwentyEight.direction_ne_eighteen a ha d hd h

private theorem two_normals {n} {a : Cube n → Int} (z : Cube n) (hz : z ∈ foldOddSupport a)
    (small : hRank (foldOddSupport a) + 1 < n+1) :
    ∃ u v : OddNormal a, u.axis ≠ origin n ∧ v.axis ≠ origin n ∧ u.axis ≠ v.axis := by
  let xs := foldOddSupport a
  change hRank xs + 1 < n+1 at small
  obtain ⟨y,hy,cy⟩ := RankNormals.proper_normal xs z hz (by omega)
  obtain ⟨p,hp⟩ := RankNormals.flipped hy z
  have bound : hRank (p::xs) ≤ 1 + hRank xs := hRank_adjoin [p] xs
  obtain ⟨v,hv,cv⟩ := RankNormals.proper_normal (p::xs) z (List.mem_cons_of_mem _ hz)
    (by change hRank xs + 1 < n+1 at small; omega)
  let norm (x) (cx : ∀ t ∈ xs, character n t x = character n z x) : OddNormal a :=
    ⟨x,character n z x,character_sign _ _ _,fun t ht => cx t ((mem_foldOddSupport _ _).mpr (by omega))⟩
  exact ⟨norm y cy,norm v (fun t ht => cv t (List.mem_cons_of_mem _ ht)),hy,hv,
    fun (eq : y=v) => hp (eq ▸ cv p (by simp))⟩

theorem no_second_rows (hyp : FlatOddRank) {a i : Cube 13 → Int} (rows : BranchPair 13 a i) : False := by
  obtain ⟨z,hz⟩ := odd_position rows
  have mem := (mem_foldOddSupport a z).mpr (by omega)
  have size := odd_weight rows
  change CapHigh.oddWeight a = countMag 13 1 a at size
  rcases rows.counts with ⟨wt,_,_⟩|⟨wt,_,db⟩|⟨wt,_,_⟩
  · have lo := rank_from_full z mem (full_of_weight48 rows wt)
    have hi := hyp a rows.activeFlat 48 (size.trans wt) (by decide)
    omega
  · have hi := hyp a rows.activeFlat 44 (size.trans wt) (by decide)
    obtain ⟨u,v,hu,hv,hne⟩ := two_normals z mem (by omega)
    have lo := two_normals_need_six rows u v hu hv hne
    omega
  · have hi := hyp a rows.activeFlat 40 (size.trans wt) (by decide)
    obtain ⟨u,v,w,hu,hv,hw,uv,vw,uw,ind⟩ := RankNormals.three_normals a z mem (by omega)
    exact ind (no_three_normals rows u v w hu hv hw uv vw uw)

theorem sharp14_of_odd_rank (hyp : FlatOddRank) : HasWitness 14 ∧ UpperBound := by
  refine ⟨has_witness_14,?_⟩
  intro n hn
  by_cases large : 15 ≤ n
  · obtain ⟨a,ha⟩ := normalize_to_15 projection_step n large hn
    have cap := cap_of_rank hyp a ha
    obtain ⟨d,hd,hm⟩ := exists_four 15 a ha cap
    obtain ⟨v,w,rows⟩ := two_quotients 13 a ha cap d hd hm
    exact (no_second_rows hyp rows).elim
  · omega

end Walsh64.OddRankEndpoint
