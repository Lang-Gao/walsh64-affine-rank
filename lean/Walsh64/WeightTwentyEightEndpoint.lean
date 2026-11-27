import Walsh64.WeightTwentyEightFibers
import Walsh64.WeightTwentyEightRank

namespace Walsh64.WeightTwentyEight

open PlaneRank CapHigh CapMiddle

/-- Twenty-eight odd positions of a 16-divisible integer spectrum have
affine dimension at most seven. -/
theorem rank_of_twenty_eight {n} (g : Cube n → Int) (div : Divisible 16 g)
    (weight : oddWeight g=28) : hRank (foldOddSupport g) ≤ 8 := by
  obtain low | ⟨u,s,sg,small,big,af⟩ := eight_flat_cut_or_low g div weight
  · omega
  · obtain ⟨p,U,μ,dim,oneA,shape,tw,mass,cover⟩ := label_data g u s sg af big
      (opposite_intersection g div u s sg small big)
    have lr := WeightTwentyEightLabels.label_bound (SpanQuotient.proj U) (SpanQuotient.linear U)
      g div u s sg (SpanQuotient.proj U p) oneA μ (fun z => by rcases shape z with h|h|h <;> omega) tw mass
    have totalRank := WeightTwentyEightRank.hRank_project U (foldOddSupport g) p (foldSupport μ) cover
    omega

/-- The same sharp bound applies in any ambient cube to a binary set
of 28 points with all cubic and lower moments even. -/
theorem cubic_rank {n} (s : Cube n → Int) (binary : ∀ t, s t=0 ∨ s t=1)
    (mom : ∀ m ∈ Terminal.monomials n 3, total n (fun t => s t * monomial n m t)%2=0)
    (weight : total n s=28) : hRank (foldOddSupport s) ≤ 8 := by
  obtain ⟨g,div,eq⟩ := MomentLift.lift_moments n 4 s (fun m hm => mom m (MomentLift.mask_covered n 3 m hm))
  have residue (t) : g t%2 = s t := by
    rw [eq]; rcases binary t with h|h <;> rw [h] <;> decide
  have rankBound := rank_of_twenty_eight g div ((congrArg (total n) (funext residue)).trans weight)
  simpa only [foldOddSupport,eq] using rankBound

theorem catalogue_bound_28 : CubicRankBound 28 8 :=
  fun s binary mom wt => cubic_rank s binary mom wt

/-- A full-rank 15-dimensional candidate cannot have an eighteen-pair
direction. The cubic-set rank bound is proved within this development. -/
theorem direction_ne_eighteen (f : Cube 15 → Int) (hf : CubeWitness 15 f)
    (d : Cube 15) (hd : d ≠ origin 15) :
    pairSum 15 (fun p => atMag 1 (f p)) d ≠ 18 :=
  CapMiddle.direction_ne_eighteen catalogue_bound_28 f hf d hd

end Walsh64.WeightTwentyEight
