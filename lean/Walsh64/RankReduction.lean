import Walsh64.SparseSlices

namespace Walsh64

theorem odd_weight {n} {a i : Cube n → Int} (rows : BranchPair n a i) :
    total n (fun t => a t % 2) = countMag n 1 a := by
  apply congrArg (total n); funext t
  rcases rows.activeValues t with (h|h|h)|(h|h)|(h|h) <;> simp [atMag,h]

theorem odd_position {n} {a i : Cube n → Int} (rows : BranchPair n a i) :
    ∃ t, a t % 2 ≠ 0 := by
  apply Classical.byContradiction; intro none
  have hz : (fun t => a t % 2) = (fun _ => 0) := by
    funext t; apply Classical.byContradiction; intro h; exact none ⟨t,h⟩
  have w := odd_weight rows
  rw [hz,total_zero] at w
  have h := rows.counts; omega

theorem inactive_full {n} {a i : Cube n → Int} (rows : BranchPair n a i) : FullAffine n i := by
  intro y k con
  have odd (t) (ht : a t % 2 ≠ 0) : character n t y = k := by
    apply con
    intro h; rw [rows.sameOdd,h] at ht; contradiction
  obtain ⟨v,hv⟩ := odd_position rows
  have hk := character_sign n v y
  rw [odd v hv] at hk
  apply rows.unionSpan y k
  intro t ht; rcases ht with ha|hi
  · exact active_hull rows y k hk odd t ha
  · exact con t hi

/-- A nonzero normal constant on the odd support must put at least four
of the inactive branch's doubled positions on the opposite side. -/
theorem outside_four {n} {a i : Cube n → Int} (rows : BranchPair n a i)
    (y : Cube n) (hy : y ≠ origin n) (k : Int)
    (odd : ∀ t, a t % 2 ≠ 0 → character n t y = k) :
    4 ≤ total n (fun t => if character n t y = k then 0 else atMag 2 (i t)) := by
  obtain ⟨v,hv⟩ := odd_position rows
  have hk := character_sign n v y
  rw [odd v hv] at hk
  have opp : -k = 1 ∨ -k = -1 := by omega
  have eq (t) : max (slice n i y (-k) t) (-(slice n i y (-k) t)) =
      2 * (if character n t y = k then 0 else atMag 2 (i t)) := by
    by_cases hit : character n t y = k
    · have miss : character n t y ≠ -k := by omega
      simp only [slice,if_neg miss,if_pos hit]; decide
    · have hs := character_sign n t y
      have ho : character n t y = -k := by omega
      have hr : i t % 2 = 0 := by
        by_cases e : i t % 2 = 0
        · exact e
        · exact (hit (odd t (by rwa [rows.sameOdd]))).elim
      simp only [slice,if_pos ho,if_neg hit]
      rcases rows.inactiveValues t with (h|h|h)|(h|h) <;> simp [atMag,h] at hr ⊢ <;> decide
  let other := fun t => if character n t y = k then 0 else atMag 2 (i t)
  have hm : mass n (slice n i y (-k)) = 2*total n other := by
    rw [← total_mul]; exact congrArg (total n) (funext eq)
  by_cases h : 4 ≤ total n other
  · exact h
  · have hz := small_slice_zero n i (fun x => signs_of_square _ (rows.inactiveFlat x)) y (-k) opp
        (by omega)
    apply (hy (inactive_full rows y k ?_)).elim
    intro t ht
    by_cases same : character n t y = k
    · exact same
    · have sig := character_sign n t y
      have hit : character n t y = -k := by omega
      exact (ht (by simpa [slice,hit] using hz t)).elim

/-- These are the rank facts still required after the two actual quotients,
all moment equations and the active-branch affine-hull containment. -/
def RankAfterFolding : Prop :=
  ∀ a i : Cube 13 → Int, BranchPair 13 a i →
    countMag 13 1 a = 48 ∧ FullAffine 13 (fun t => a t % 2)

theorem four_pair_to_sector_of_rank (rank : RankAfterFolding) : FourPairToSector := by
  intro f hw cap d hd four
  obtain ⟨a,i,rows⟩ := two_quotients 13 f hw cap d hd four
  obtain ⟨wt,span⟩ := rank a i rows
  exact ⟨a,rows.activeFlat,fun t => by dsimp only; omega,(odd_weight rows).trans wt,
    span,flat_odd_moments13 a rows.activeFlat⟩

theorem upper_bound_of_cap_rank_catalogue (cap : MultiplicityCap15)
    (rank : RankAfterFolding) (catalogue : CatalogueCoverage) : UpperBound :=
  upper_bound_of_cap_quotient_catalogue cap (four_pair_to_sector_of_rank rank) catalogue

end Walsh64
