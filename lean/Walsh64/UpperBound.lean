import Walsh64.Projection
import Walsh64.Sector

/-! The exact upper-bound target and the open obligations of the
formalization. The obligations below are propositions and appear on the
left of implications. This module introduces no project axioms. -/
namespace Walsh64

def CubeWitness (n : Nat) (f : Cube n → Int) : Prop :=
  FullAffine n f ∧ (∀ t, signedOrZero (f t)) ∧ countMag n 1 f = 64 ∧
    (∀ x, walsh n f x * walsh n f x = 64)

def HasWitness (n : Nat) : Prop := ∃ f, CubeWitness n f
def UpperBound : Prop := ∀ n, HasWitness n → n ≤ 14

/-- A square-free coordinate monomial with the given bit mask. -/
def monomial : (n : Nat) → Nat → Cube n → Int
  | 0, _, _ => 1
  | n+1, m, (b,t) => if m.testBit 0 && !b then 0 else monomial n (m/2) t

/-- The odd support is a 0/1 function. Includes its weight, full affine
span, and all moment conditions defining the finite classification sector. -/
def Sector48 (s : Cube 13 → Int) : Prop :=
  (∀ t, s t = 0 ∨ s t = 1) ∧ total 13 s = 48 ∧ FullAffine 13 s ∧
    ∀ mask ∈ Terminal.monomials 13 3,
      total 13 (fun t => s t * monomial 13 mask t) % 2 = 0

def ProjectionStep : Prop := ∀ n, 15 ≤ n → HasWitness (n+1) → HasWitness n

def GeometricReduction : Prop :=
  HasWitness 15 → ∃ g : Cube 13 → Int,
    (∀ x, walsh 13 g x * walsh 13 g x = 64) ∧ Sector48 (fun t => g t % 2)

def CatalogueCoverage : Prop :=
  ∀ s, Sector48 s → ∃ (m : Terminal.Model) (c : Coordinates 13),
    ∀ t, s (c.position t) = Terminal.support m t

theorem normalize_to_15 (step : ProjectionStep) (n : Nat) (large : 15 ≤ n)
    (hw : HasWitness n) : HasWitness 15 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n < 15
    · have he : n+1 = 15 := by omega
      exact he ▸ hw
    · exact ih (by omega) (step n (by omega) hw)

theorem upper_bound_of_obligations (projection : ProjectionStep)
    (geometry : GeometricReduction) (catalogue : CatalogueCoverage) : UpperBound := by
  intro n hw
  by_cases large : 15 ≤ n
  · obtain ⟨g,flat,sector⟩ := geometry (normalize_to_15 projection n large hw)
    obtain ⟨m,c,h⟩ := catalogue _ sector
    exact (Terminal.excludes_in_coordinates m c g 64 h flat).elim
  · omega

end Walsh64
