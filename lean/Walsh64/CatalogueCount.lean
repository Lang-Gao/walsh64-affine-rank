import Walsh64.CatalogueMembership
import Walsh64.AffineEquivalence

namespace Walsh64.CatalogueCount

open Terminal CatalogueMembership

/-- A representative-free statement that the sector contains at most k
ordinary affine equivalence classes. -/
def AtMost {n} (sector : (Cube n → Int) → Prop) (k : Nat) : Prop :=
  ∀ f : Fin (k+1) → Cube n → Int, (∀ i, sector (f i)) →
    ∃ i j, i ≠ j ∧ AffinelyEquivalent (f i) (f j)

/-- Appending a hypothetical new class to k pairwise inequivalent
representatives would violate the class count. -/
theorem exhaust {n k} {sector : (Cube n → Int) → Prop} (count : AtMost sector k)
    (reps : Fin k → Cube n → Int) (inside : ∀ i, sector (reps i))
    (distinct : ∀ i j, AffinelyEquivalent (reps i) (reps j) → i = j)
    {s} (hs : sector s) : ∃ i, AffinelyEquivalent s (reps i) := by
  let f : Fin (k+1) → Cube n → Int := Fin.cases s reps
  have ok : ∀ i, sector (f i) := Fin.cases hs inside
  obtain ⟨i,j,ne,eq⟩ := count f ok
  revert j
  refine Fin.cases ?_ (fun a => ?_) i
  · exact Fin.cases (fun bad _ => (bad rfl).elim) (fun j _ e => ⟨j,e⟩)
  · exact Fin.cases (fun _ e => ⟨a,e.symm⟩) (fun j bad e => (bad (congrArg Fin.succ (distinct a j e))).elim)

def directions (xs : List Nat) := xs.flatMap (fun a => xs.map (fun b => a ^^^ b))

private theorem sumset {n} (xs : List Nat) (z : Cube n) :
    indicator n (directions xs) z = 1 ↔ ∃ p q, indicator n xs p = 1 ∧
      indicator n xs q = 1 ∧ vxor n p q = z := by
  simp only [mem_bits,List.mem_map,directions,List.mem_flatMap]
  constructor
  · rintro ⟨_,⟨a,ha,b,hb,rfl⟩,rfl⟩
    exact ⟨_,_,⟨a,ha,rfl⟩,⟨b,hb,rfl⟩,(bits_xor _ _ _).symm⟩
  · rintro ⟨_,_,⟨a,ha,rfl⟩,⟨b,hb,rfl⟩,rfl⟩
    exact ⟨_,⟨a,ha,b,hb,rfl⟩,bits_xor _ _ _⟩

theorem direction_invariant {n} {xs ys : List Nat} (h : AffinelyEquivalent (indicator n xs) (indicator n ys)) :
    total n (indicator n (directions xs)) = total n (indicator n (directions ys)) := by
  obtain ⟨e,eq⟩ := h
  have transport (z) : indicator n (directions xs) (e.linear z) = indicator n (directions ys) z := by
    have iff : indicator n (directions xs) (e.linear z) = 1 ↔ indicator n (directions ys) z = 1 := by
      rw [sumset,sumset]; constructor
      · rintro ⟨p,q,hp,hq,dir⟩
        refine ⟨e.symm.position p,e.symm.position q,?_,?_,e.linear_injective ?_⟩
        · rwa [←eq,e.position_symm]
        · rwa [←eq,e.position_symm]
        · rwa [←e.position_xor,e.position_symm,e.position_symm]
      · rintro ⟨p,q,hp,hq,rfl⟩
        exact ⟨e.position p,e.position q,(eq p).trans hp,(eq q).trans hq,e.position_xor _ _⟩
    rcases binary n (directions xs) (e.linear z) with a|a <;>
      rcases binary n (directions ys) z with b|b <;> omega
  have perm := perm_sum (e.linear_perm.map (indicator n (directions xs)))
  rw [total_list,total_list]
  simpa only [List.map_map,Function.comp_def,funext transport] using perm.symm

/-- Counts occupied leaves of a radix trie, including the zero direction. -/
def occupied : Nat → List Nat → Int
  | 0, xs => if xs.isEmpty then 0 else 1
  | n+1, xs => occupied n ((xs.filter (fun a => a.testBit 0 == false)).map (·/2)) +
               occupied n ((xs.filter (fun a => a.testBit 0 == true)).map (·/2))

theorem total_trie (n) (xs : List Nat) : total n (indicator n xs) = occupied n xs := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih => simp only [total,indicator,occupied,ih]

def signature : Model → Int
  | .join24 => 703 | .row12 => 643 | .row13 => 685 | .row14 => 709 | .quotientA => 814 | .quotientB => 797

set_option maxRecDepth 20000
set_option maxHeartbeats 16000000

private theorem computed (m : Model) : occupied 13 (directions (points m)) = signature m := by cases m <;> decide

theorem models_inequivalent {a b : Model} (e : AffinelyEquivalent (support a) (support b)) : a=b := by
  have h := direction_invariant e
  change total 13 (indicator 13 (directions (points a))) = total 13 (indicator 13 (directions (points b))) at h
  rw [total_trie,total_trie,computed,computed] at h
  cases a <;> cases b <;> simp_all [signature]

def six (i : Fin 6) : Model :=
  [Model.join24,.row12,.row13,.row14,.quotientA,.quotientB].getD i.val .join24

private theorem six_injective : ∀ i j, six i = six j → i = j := by decide

theorem terminal_of_count (count : AtMost Sector48 6) : CatalogueCoverage := by
  intro s hs
  obtain ⟨i,eq⟩ := exhaust count (fun i => support (six i)) (fun i => sector13 (six i))
    (fun i j e => six_injective i j (models_inequivalent e)) hs
  exact ⟨six i,eq.coordinates⟩

theorem eight_of_count (count : AtMost Sector14 1) : CapEightCatalogue.Catalogue48 := by
  intro s binary moments weight full
  obtain ⟨_,eq⟩ := exhaust count (fun _ => CapEightCatalogue.representative) (fun _ => sector14)
    (fun i j _ => by omega) ⟨binary,weight,full,moments⟩
  exact eq.coordinates

end Walsh64.CatalogueCount
