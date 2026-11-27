import Walsh64.CapTen
import Walsh64.CapTwelve

namespace Walsh64.CapTwelve

/-- No forty-point binary set in dimension fourteen with even moments
through degree three has affine rank at least twelve. -/
def Catalogue40 : Prop :=
  ∀ s : Cube 14 → Int, (∀ t, s t = 0 ∨ s t = 1) →
    (∀ m ∈ Terminal.monomials 14 3, total 14 (fun t => s t * monomial 14 m t) % 2 = 0) →
    total 14 s = 40 →
    (∀ u v w : OddNormal s, u.axis ≠ origin 14 → v.axis ≠ origin 14 → w.axis ≠ origin 14 →
      u.axis ≠ v.axis → v.axis ≠ w.axis → u.axis ≠ w.axis → (u.product v).axis = w.axis) → False

private def branchNormal {n t f} (rows : CapTen.DirectionRows n t f) (b : Bool)
    (u : OddNormal (f false)) : OddNormal (f b) :=
  ⟨u.axis,u.sign,u.isSign,fun x odd => u.constant x (by rwa [←rows.common b x])⟩

private def parityNormal {n a} (u : @OddNormal n (fun t => a t % 2)) : OddNormal a :=
  ⟨u.axis,u.sign,u.isSign,fun t ht => u.constant t (by simpa using ht)⟩

theorem direction_ne_twelve (cat : Catalogue40) (a : Cube 15 → Int) (ha : CubeWitness 15 a)
    (d : Cube 15) (hd : d ≠ origin 15) :
    pairSum 15 (fun t => atMag 1 (a t)) d ≠ 12 := by
  intro twelve
  obtain ⟨f,rows⟩ := CapTen.direction_rows (n:=14) a ha d hd 12 twelve
  have dep : CapTen.DependentCuts f := by
    intro b u v hu hv
    have six : countMag 14 2 (f b) ≤ 6 := by have h := rows.doubles b; omega
    exact two_cuts_dependent (f b) (rows.flat b) (rows.values b) six
      (branchNormal rows b u) (branchNormal rows b v) hu hv
  let s := fun t => f false t % 2
  have one (t) : s t = 0 ∨ s t = 1 := by dsimp [s]; omega
  exact cat s one (CapTen.flat_odd_moments14 _ (rows.flat false)) rows.weight
    (fun u v w hu hv hw huv hvw huw => CapTen.no_three_of_dependent rows dep
      (parityNormal u) (parityNormal v) (parityNormal w) hu hv hw huv hvw huw)

end Walsh64.CapTwelve