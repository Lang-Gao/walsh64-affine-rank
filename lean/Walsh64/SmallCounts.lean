import Walsh64.CatalogueCount
import Walsh64.EvaluationCode

namespace Walsh64.SmallCounts

open Terminal CatalogueMembership CatalogueCount
abbrev M := Intermediate.Model

/-- Affine codimension at most one or at most two, in the normal-vector
form used by the original reductions. -/
def One {n} (s : Cube n → Int) := ∀ u v : OddNormal s,
  u.axis ≠ origin n → v.axis ≠ origin n → u.axis = v.axis

def Two {n} (s : Cube n → Int) := ∀ u v w : OddNormal s,
  u.axis ≠ origin n → v.axis ≠ origin n → w.axis ≠ origin n →
  u.axis ≠ v.axis → v.axis ≠ w.axis → u.axis ≠ w.axis → (u.product v).axis = w.axis

def Sector (n : Nat) (w : Int) (normal : (Cube n → Int) → Prop) (s : Cube n → Int) : Prop :=
  (∀ p, s p = 0 ∨ s p = 1) ∧ total n s = w ∧
  (∀ mask ∈ monomials n 3, total n (fun p => s p * monomial n mask p) % 2 = 0) ∧ normal s

private def padded (m : M) (k : Nat) := (Intermediate.points m).map (· * 2^k)
private def rep (m : M) (k : Nat) := indicator (Intermediate.dim m+k) (padded m k)

private theorem bits_pad (n k p : Nat) :
    bits (n+k) (p*2^k) = Intermediate.liftDirection k (bits n p) := by
  induction k with
  | zero => simp [Intermediate.liftDirection]
  | succ k ih => simp [bits,Nat.pow_succ,←Nat.mul_assoc,Intermediate.liftDirection,ih]

private theorem extend_bits (n k) (xs : List Nat) (v : Cube (n+k)) :
    indicator (n+k) (xs.map (· * 2^k)) v = Intermediate.extend k (indicator n xs) v := by
  rw [indicator_eq]
  simp only [List.map_map,Function.comp_def,bits_pad,List.mem_map]
  induction k with
  | zero => simpa only [Intermediate.liftDirection,Intermediate.extend,List.mem_map] using (indicator_eq n xs v).symm
  | succ k ih =>
    obtain ⟨b,v⟩ := v
    cases b
    · have eq (x : Nat) : (Intermediate.liftDirection (k+1) (bits n x) = ((false,v) : Cube (n+(k+1)))) ↔
          (Intermediate.liftDirection k (bits n x) = v) :=
        ⟨congrArg Prod.snd,congrArg (fun y => (false,y))⟩
      simpa only [eq,Intermediate.extend] using ih v
    · have ne (x : Nat) : Intermediate.liftDirection (k+1) (bits n x) ≠ ((true,v) : Cube (n+(k+1))) :=
        fun h => Bool.noConfusion (congrArg Prod.fst h)
      simp only [ne, and_false,exists_false,if_false,Intermediate.extend,if_true]

private theorem rep_eq (m : M) (k) : rep m k = Intermediate.extend k (indicator _ (Intermediate.points m)) :=
  funext (extend_bits _ k _)

private def trim {n} : (k : Nat) → Cube (n+k) → Cube n
  | 0, p => p
  | k+1, p => trim k p.2

private theorem normal_trim {m k} (u : OddNormal (rep m k)) :
    trim k u.axis = origin (Intermediate.dim m) := by
  let n := Intermediate.dim m
  have char (k) (v : Cube n) (y : Cube (n+k)) :
      character (n+k) (Intermediate.liftDirection k v) y = character n v (trim k y) := by
    induction k with
    | zero => rfl
    | succ k ih => simpa only [Intermediate.liftDirection,character,Bool.false_and,Bool.false_eq_true,↓reduceIte,trim] using ih y.2
  have own (k) (v : Cube n) :
      Intermediate.extend k (indicator n (Intermediate.points m)) (Intermediate.liftDirection k v) =
        indicator n (Intermediate.points m) v := by
    induction k with
    | zero => rfl
    | succ k ih => exact ih
  apply full_of_basis (Intermediate.coordinate_span m) _ u.sign
  intro v hv
  rw [←char k v u.axis]
  apply u.constant
  rw [rep_eq,own]
  change indicator n (Intermediate.points m) v ≠ 0 at hv
  have he := (binary n (Intermediate.points m) v).resolve_left hv
  rw [he]; decide

private theorem rep_one (m : M) : One (rep m 1) := by
  intro u v hu hv
  have a := normal_trim u; have b := normal_trim v
  generalize eu : u.axis = ua at *
  generalize ev : v.axis = va at *
  obtain ⟨u,us⟩ := ua
  obtain ⟨v,vs⟩ := va
  change us = _ at a; change vs = _ at b
  subst us; subst vs
  cases u <;> cases v <;> simp_all [origin]

private theorem rep_two (m : M) : Two (rep m 2) := by
  intro u v w hu hv hw huv hvw huw
  change vxor _ u.axis v.axis = w.axis
  have a := normal_trim u; have b := normal_trim v; have c := normal_trim w
  generalize eu : u.axis = ua at *
  generalize ev : v.axis = va at *
  generalize ew : w.axis = wa at *
  obtain ⟨u,x,us⟩ := ua
  obtain ⟨v,y,vs⟩ := va
  obtain ⟨w,z,ws⟩ := wa
  change us = _ at a; change vs = _ at b; change ws = _ at c
  subst us; subst vs; subst ws
  have oo := (xor_origin_iff (Intermediate.dim m) (origin _) (origin _)).mpr rfl
  cases u <;> cases x <;> cases v <;> cases y <;> cases w <;> cases z <;>
    first | exact (hu rfl).elim | exact (hv rfl).elim | exact (hw rfl).elim | exact (huv rfl).elim | exact (hvw rfl).elim | exact (huw rfl).elim | simp only [vxor,oo]; rfl

set_option maxRecDepth 20000
set_option maxHeartbeats 16000000

private inductive Example | forty | joined1 | projected1 | joined2 | projected2
private def model : Example → M
  | .forty => .forty | .joined1 | .joined2 => .joined44 | .projected1 | .projected2 => .projected44
private def extra : Example → Nat
  | .joined1 | .projected1 => 1 | _ => 2

private theorem nodup (i : Example) :
    ((padded (model i) (extra i)).map (bits (Intermediate.dim (model i)+extra i))).Nodup := by cases i <;> decide

private theorem sparse (i : Example) :
    let n := Intermediate.dim (model i)+extra i
    (monomials n 3).all (fun mask =>
      ((padded (model i) (extra i)).countP (fun v => v &&& mask == mask)) % 2 == 0) = true := by
  cases i <;> decide

private theorem bounded (i : Example) :
    let n := Intermediate.dim (model i)+extra i
    (monomials n 3).all (fun mask => decide (mask < 2^n)) = true := by cases i <;> decide

private theorem member (i : Example) :
    let m := model i
    let k := extra i
    Sector (Intermediate.dim m+k) (Intermediate.weight m)
      (if k=1 then One else Two) (rep m k) := by
  dsimp only
  refine ⟨binary _ _,(weight (nodup i)).trans ?_,?_,?_⟩
  · simp only [padded,List.length_map,(Intermediate.size_and_distinct _).1]
  · intro mask hm
    have bound : mask < 2^(Intermediate.dim (model i)+extra i) := by
      simpa using List.all_eq_true.mp (bounded i) mask hm
    rw [rep,moment_total (nodup i) bound]
    have even : ((padded (model i) (extra i)).countP (fun v => v &&& mask == mask)) % 2 = 0 := by
      simpa using List.all_eq_true.mp (sparse i) mask hm
    omega
  · cases i <;> first | exact rep_one _ | exact rep_two _

private theorem distinguish (k : Nat) (hk : k=1 ∨ k=2) :
    ¬ AffinelyEquivalent (rep .joined44 k) (rep .projected44 k) := by
  intro eq
  have h := direction_invariant eq
  rw [total_trie,total_trie] at h
  have cert (k : Nat) (hk : k=1 ∨ k=2) :
      occupied (12+k) (directions (padded .joined44 k)) = 591 ∧
      occupied (12+k) (directions (padded .projected44 k)) = 691 := by
    rcases hk with rfl|rfl <;> decide
  have ⟨a,b⟩ := cert k hk
  change occupied (12+k) (directions (padded .joined44 k)) =
    occupied (12+k) (directions (padded .projected44 k)) at h
  omega

private theorem cover44 {k} (normal : (Cube (12+k) → Int) → Prop)
    (count : AtMost (Sector (12+k) 44 normal) 2)
    (left : Sector (12+k) 44 normal (rep .joined44 k))
    (right : Sector (12+k) 44 normal (rep .projected44 k))
    (hk : k=1 ∨ k=2) {s : Cube (12+k) → Int} (hs : Sector _ 44 normal s) :
    RealizesIntermediate .joined44 k s ∨ RealizesIntermediate .projected44 k s := by
  let rs (i : Fin 2) := if i=0 then rep .joined44 k else rep .projected44 k
  have mem (i) : Sector _ 44 normal (rs i) := by dsimp [rs]; split <;> assumption
  have uniq (i j) (eq : AffinelyEquivalent (rs i) (rs j)) : i=j := by
    by_cases az : i=0 <;> by_cases bz : j=0
    · omega
    · exact (distinguish k hk (by simpa [rs,az,bz] using eq)).elim
    · exact (distinguish k hk (by simpa [rs,az,bz] using eq.symm)).elim
    · omega
  obtain ⟨i,eq⟩ := exhaust count rs mem uniq hs
  obtain ⟨c,law⟩ := eq.coordinates
  by_cases az : i=0
  · left; refine ⟨c,?_⟩
    intro p; simp only [law,rs,if_pos az,←rep_eq]
    rcases binary _ (padded .joined44 k) p with h|h <;> simp [rep,h]
  · right; refine ⟨c,?_⟩
    intro p; simp only [law,rs,if_neg az,←rep_eq]
    rcases binary _ (padded .projected44 k) p with h|h <;> simp [rep,h]

/-- Two classes at weight 44, affine dimension at least 12, in the
14-dimensional quotient suffice for the ten-pair obstruction. -/
theorem ten_of_count (count : AtMost (Sector 14 44 Two) 2) : CapTen.Catalogue44 := by
  intro s bin moments wt norm
  exact cover44 (k:=2) Two count (member .joined2) (member .projected2) (.inr rfl) ⟨bin,wt,moments,norm⟩

/-- Ordinary orbit counts for the high-rank 40- and 44-point sectors
supply the smaller, second-quotient classification obligation. -/
theorem small_of_counts (forty : AtMost (Sector 13 40 Two) 1)
    (fortyFour : AtMost (Sector 13 44 One) 2) : SmallSetCatalogue := by
  intro s bin moments wt two one
  rcases wt with wt|wt
  · obtain ⟨_,eq⟩ := exhaust forty (fun _ => rep .forty 2) (fun _ => member .forty)
      (fun i j _ => by omega) ⟨bin,wt,moments,two⟩
    obtain ⟨c,law⟩ := eq.coordinates
    left; refine ⟨c,?_⟩
    intro p; rw [law,←rep_eq]
    rcases binary _ (padded .forty 2) p with h|h <;> simp [rep,h]
  · exact Or.inr (cover44 (k:=1) One fortyFour (member .joined1) (member .projected1) (.inl rfl)
      ⟨bin,wt,moments,one wt⟩)

end Walsh64.SmallCounts
