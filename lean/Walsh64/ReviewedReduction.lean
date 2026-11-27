import Walsh64.FourOutsidePlane
import Walsh64.EndpointCube

namespace Walsh64

/-- Coverage on binary indicator functions in the ambient cube. All hypotheses
are properties of the set: cubic moments, size and ordinary affine normals. -/
def SmallSetCatalogue : Prop :=
  ∀ s : Cube 13 → Int, (∀ t, s t = 0 ∨ s t = 1) →
    (∀ m ∈ Terminal.monomials 13 3, total 13 (fun t => s t * monomial 13 m t) % 2 = 0) →
    (total 13 s = 40 ∨ total 13 s = 44) →
    (∀ u v w : OddNormal s, u.axis ≠ origin 13 → v.axis ≠ origin 13 → w.axis ≠ origin 13 →
      u.axis ≠ v.axis → v.axis ≠ w.axis → u.axis ≠ w.axis → (u.product v).axis = w.axis) →
    (total 13 s = 44 → ∀ u v : OddNormal s, u.axis ≠ origin 13 → v.axis ≠ origin 13 →
      u.axis = v.axis) →
    RealizesIntermediate .forty 2 s ∨ RealizesIntermediate .joined44 1 s ∨
      RealizesIntermediate .projected44 1 s

private def normalOfParity {n} {a : Cube n → Int} (u : OddNormal (fun t => a t % 2)) : OddNormal a :=
  ⟨u.axis,u.sign,u.isSign,fun t ht => u.constant t (by simpa using ht)⟩

private theorem realizesOfParity {m k} {a : Cube (Intermediate.dim m+k) → Int}
    (h : RealizesIntermediate m k (fun t => a t % 2)) : RealizesIntermediate m k a := by
  obtain ⟨c,eq⟩ := h
  exact ⟨c,fun t => by simpa using eq t⟩

theorem small_coverage_of_set_catalogue (cat : SmallSetCatalogue) : SmallSectorCoverage := by
  intro a i rows weights
  let s := fun t => a t % 2
  have mass : total 13 s = countMag 13 1 a := odd_weight rows
  have one (t) : s t = 0 ∨ s t = 1 := by dsimp only [s]; omega
  obtain h|h|h := cat s one (flat_odd_moments13 a rows.activeFlat) (by omega)
    (fun u v w hu hv hw huv hvw huw => no_three_normals rows
      (normalOfParity u) (normalOfParity v) (normalOfParity w) hu hv hw huv hvw huw) (by
      intro wt u v hu hv
      apply Classical.byContradiction; intro diff
      have atLeast := two_normals_need_six rows (normalOfParity u) (normalOfParity v) hu hv diff
      have cnt := rows.counts
      omega)
  · exact Or.inl (realizesOfParity h)
  · exact Or.inr (Or.inl (realizesOfParity h))
  · exact Or.inr (Or.inr (realizesOfParity h))

/-- The remaining rank-12 geometry may assume the actual outside plane and
its sign law. This supplies the first step of the four-point-bucket proof. -/
def CoplanarOutsideImpossible : Prop :=
  ∀ a i : Cube 13 → Int, BranchPair 13 a i → countMag 13 1 a = 48 →
    ∀ u : OddNormal a, u.axis ≠ origin 13 →
      (∀ v : OddNormal a, v.axis ≠ origin 13 → v.axis = u.axis) →
      (∀ t, atMag 2 (i t) = 1 → character 13 t u.axis ≠ u.sign) →
      ∀ p q r s : Cube 13,
        (cubeList 13).filter (fun t => decide (atMag 2 (i t) = 1)) = [p,q,r,s] →
        [p,q,r,s].Nodup → vxor 13 p q = vxor 13 r s →
        (i p / 2)*(i q / 2)*(i r / 2)*(i s / 2) = 1 → False

theorem four_outside_of_plane_obstruction (plane : CoplanarOutsideImpossible) : FourOutsideImpossible := by
  intro a i rows weight u hu unique outside
  obtain ⟨p,q,r,s,pts,nd,eq,signs⟩ := four_outside_plane rows weight u hu
  exact plane a i rows weight u hu unique outside p q r s pts nd eq signs

/-- Attainment and the conditional upper bound now use exactly the same
predicate on exactly the same binary cubes. -/
theorem sharp14_of_cap_plane_catalogues (cap : MultiplicityCap15) (small : SmallSetCatalogue)
    (plane : CoplanarOutsideImpossible) (terminal : CatalogueCoverage) :
    HasWitness 14 ∧ UpperBound :=
  ⟨has_witness_14, upper_bound_of_cap_four_outside_catalogues cap
    (small_coverage_of_set_catalogue small) (four_outside_of_plane_obstruction plane) terminal⟩

end Walsh64
