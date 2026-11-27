import Walsh64.PlaneCoordinates
import Walsh64.GaussianRow

namespace Walsh64

/-- A normalized row with four exterior doubles cannot have a
full-dimensional signed inner support in dimension 12 or higher. -/
theorem four_point_bucket_rank {n} (f : Cube (n+3) → Int) (large : 10 ≤ n)
    (flat : Flat64 (n+3) f) (single : ∀ t, signedOrZero (f (false,t)))
    (outside : ∀ b d (t : Cube n), f (true,b,d,t) = if t = origin n then 2 else 0) :
    ¬ FullAffine (n+2) (fun t => f (false,t)) := by
  obtain ⟨g,h,j,rows⟩ := plane_fold_of_normalized f flat single outside
  exact PlaneRank.folded_not_full rows large (GaussianRow.folded_row_budget rows.first)
    (GaussianRow.folded_row_budget rows.second) (GaussianRow.folded_row_budget rows.third)

/-- Unconditional discharge of the geometric obligation left in round six. -/
theorem four_outside_impossible : FourOutsideImpossible := by
  intro a i rows weight u hu only _
  obtain ⟨c,z,flat,single,outside,full⟩ := PlaneCoordinates.normalized_inactive
    (n:=10) rows weight u hu only
  exact four_point_bucket_rank _ (by decide : 10 ≤ 10) flat single outside full

end Walsh64
