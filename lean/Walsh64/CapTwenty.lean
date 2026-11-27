import Walsh64.PairedSpectrum

namespace Walsh64.CapTwenty

open PlaneRank CapMiddle

/-- Five visible pairs, including cases of repeated projected labels,
have projected rank at most three. -/
theorem five_bucket_rank {n k} (m : PairedSpectrum.Model n k) (few : m.pairs.length ≤ 5) :
    rank (m.pairs.map m.site) ≤ 3 := by
  have h := VisibleRank.visible_rank m.pairs m.site m.base m.value m.vals m.visible m.flat
  omega

/-- Relative to the affine hull of its odd support, an amplitude-eight
row with at most ten doubled positions gains at most three dimensions. -/
theorem ten_doubles_rank {n} {f : Cube n → Int} (hf : Flat64 n f)
    (shape : ∀ t, signedOrZero (f t) ∨ doubled (f t)) (odd : ∃ t, f t % 2 = 1)
    (ten : countMag n 2 f ≤ 10) :
    outerRank (foldOddSupport f) (foldDoubleSupport f) ≤ 3 := by
  have h := PairedSpectrum.outer_budget hf shape odd
  have n := doubles_length f
  omega

/-- Exclude twenty unordered pairs in a genuine direction, using the
weight-24 cubic-moment catalogue bound of affine rank at most six. -/
theorem direction_ne_twenty (cat : CubicRankBound 24 7) (a : Cube 15 → Int)
    (ha : CubeWitness 15 a) (d : Cube 15) (hd : d ≠ origin 15) :
    pairSum 15 (fun v => atMag 1 (a v)) d ≠ 20 := by
  intro twenty
  obtain ⟨f,rows⟩ := CapTen.direction_rows (n:=14) a ha d hd 20 twenty
  have odd := odd_of_weight rows (by decide)
  have each (b : Bool) :
      outerRank (foldOddSupport (f false)) (foldDoubleSupport (f b)) ≤ 3 := by
    obtain ⟨t,ht⟩ := odd
    have atB : f b t % 2 = 1 := (rows.common b t).trans ht
    have count := rows.doubles b
    have bound := ten_doubles_rank (rows.flat b) (rows.values b) ⟨t,atB⟩ (by omega)
    rwa [common_odd_list rows b] at bound
  let s := fun t => f false t % 2
  have binary (x) : s x = 0 ∨ s x = 1 := by dsimp [s]; omega
  have bound := cat s binary (CapTen.flat_odd_moments14 _ (rows.flat false)) rows.weight
  have same : foldOddSupport s = foldOddSupport (f false) := by simp [foldOddSupport,s]
  rw [same] at bound
  have geom := joint_rank_bound rows odd
  have r0 := each false
  have r1 := each true
  omega

end Walsh64.CapTwenty
