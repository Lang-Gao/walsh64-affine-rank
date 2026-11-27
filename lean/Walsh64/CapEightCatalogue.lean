import Walsh64.CapTen

namespace Walsh64.CapEightCatalogue

open Terminal (bits indicator threeFlats monomials coordinate_span DifferenceSpan selection selection_in_span)

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/-- The three 4-flats have independent direction spaces in the low twelve
bits. Their affine cosets are labelled by the top two bits. -/
abbrev representative := indicator 14 threeFlats

theorem size_and_distinct :
    threeFlats.length = 48 ∧ threeFlats.Nodup ∧ threeFlats.all (· < 16384) = true := by decide

private def masks : List Nat := [2,4,16,256,196608,327680,1114112,16842752,12884901888,21474836480,73014444032,1103806595072,65536,4294967296]

private theorem selection_basis : ∀ j : Fin 14,
    selection 0 (masks[j.val]!) threeFlats = 2^j.val := by decide

theorem affine_span (j : Fin 14) : DifferenceSpan threeFlats (2^j.val) := by
  rw [←selection_basis j]
  exact selection_in_span (by decide : 0 ∈ threeFlats) threeFlats (fun _ h => h) _

theorem moments :
    (monomials 14 3).all (fun k => threeFlats.countP (fun p => p &&& k == k) % 2 == 0) = true :=
  by decide

/-- The first and second flat supply the unique pair in direction 4096. -/
theorem single_pair : pairSum 14 representative (bits 14 4096) = 1 := by decide

/-- Coverage is requested only for binary indicators with even cubic
moments, weight 48 and full affine span in the 14-dimensional cube. -/
def Catalogue48 : Prop :=
  ∀ s : Cube 14 → Int, (∀ t, s t = 0 ∨ s t = 1) →
    (∀ m ∈ monomials 14 3, total 14 (fun t => s t * monomial 14 m t) % 2 = 0) →
    total 14 s = 48 → FullAffine 14 s →
    ∃ c : Coordinates 14, ∀ t, s (c.position t) = representative t

theorem excludes_in_coordinates (f : Cube 14 → Int) (flat : Flat64 14 f) (c : Coordinates 14)
    (odd : ∀ t, f (c.position t) % 2 = representative t) : False := by
  let g := fun t => f (c.position t)
  have hg : Flat64 14 g := by
    intro x; dsimp only [g]; rw [walsh_reindex]
    rcases c.isSign x with h|h <;> simpa [h,Int.neg_mul,Int.mul_neg] using flat (c.dual x)
  have even := odd_pairs_even 14 g 64 hg (bits 14 4096) (by decide)
  rw [show (fun t => g t % 2) = representative from funext odd,single_pair] at even
  omega

theorem excludes (cat : Catalogue48) {f : Cube 14 → Int} (flat : Flat64 14 f)
    (weight : total 14 (fun t => f t % 2) = 48) (full : FullAffine 14 (fun t => f t % 2)) : False := by
  let s := fun t => f t % 2
  have one (t) : s t = 0 ∨ s t = 1 := by dsimp [s]; omega
  obtain ⟨c,eq⟩ := cat s one (CapTen.flat_odd_moments14 f flat) weight full
  exact excludes_in_coordinates f flat c eq

end Walsh64.CapEightCatalogue