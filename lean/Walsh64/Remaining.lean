import Walsh64.OuterMass

namespace Walsh64

def MultiplicityCap15 : Prop :=
  ∀ f, CubeWitness 15 f → ∀ d, d ≠ origin 15 →
    pairSum 15 (fun t => atMag 1 (f t)) d ≤ 6

/-- The remaining geometric assembly, including the rank estimates for
the second quotient. The input includes the specific four-pair direction. -/
def FourPairToSector : Prop :=
  ∀ f, CubeWitness 15 f →
    (∀ d, d ≠ origin 15 → pairSum 15 (fun t => atMag 1 (f t)) d ≤ 6) →
    ∀ d, d ≠ origin 15 → pairSum 15 (fun t => atMag 1 (f t)) d = 4 →
      ∃ g : Cube 13 → Int,
        (∀ x, walsh 13 g x * walsh 13 g x = 64) ∧ Sector48 (fun t => g t % 2)

theorem upper_bound_of_cap_quotient_catalogue
    (cap : MultiplicityCap15) (quotient : FourPairToSector) (catalogue : CatalogueCoverage) :
    UpperBound := by
  apply upper_bound_of_geometry_and_catalogue _ catalogue
  intro hw
  obtain ⟨f,hf⟩ := hw
  obtain ⟨d,hd,hm⟩ := exists_four 15 f hf (cap f hf)
  exact quotient f hf (cap f hf) d hd hm

end Walsh64
