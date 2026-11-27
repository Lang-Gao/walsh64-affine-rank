import Walsh64.Sector
import Walsh64.Profiles
import Walsh64.Coordinates

namespace Walsh64.Intermediate

open Terminal (join variety dropPivot threeFlats monomials bits indicator selection
  selection_in_span DifferenceSpan profileOf)

inductive Model where
  | forty | joined44 | projected44
  deriving DecidableEq, Repr

def dim : Model → Nat
  | .forty => 11
  | .joined44 | .projected44 => 12

def weight : Model → Nat
  | .forty => 40
  | .joined44 | .projected44 => 44

def points : Model → List Nat
  | .forty => join (List.range 16) (variety 6 [3,12]) 4
  | .joined44 =>
    let b := (List.range 128).filter fun q => (decide (q < 16)) != (q &&& 14 == 0)
    join (List.range 16) b 4
  | .projected44 =>
    let ps := threeFlats.map fun q => dropPivot 12 4096 (dropPivot 13 12304 q)
    ps.filter fun q => ps.count q % 2 == 1

def direction : Model → Nat
  | .forty => 97
  | .joined44 => 65
  | .projected44 => 33

private def basisMasks : Model → List Nat
  | .forty => [917504,2,4,16,256,1572864,1507328,196608,327680,4259840,268500992]
  | .joined44 => [1376256,2,4,16,256,196608,1310720,1114112,5570560,1075118080,4296343552,68720852992]
  | .projected44 => [6,4,14,134,98304,32774,131078,2097158,536969222,1073840134,4295065606,68719575046]

def expected : Model → List (Nat × Nat)
  | .forty => [(1,384),(4,60),(8,15),(12,3)]
  | .joined44 => [(1,448),(2,98),(6,28),(8,15),(14,1)]
  | .projected44 => [(1,645),(6,14),(7,31)]

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

theorem size_and_distinct (m : Model) :
    (points m).length = weight m ∧ (points m).Nodup ∧
    (points m).all (· < 2^(dim m)) = true := by cases m <;> decide

private theorem anchors (m : Model) : (points m).headD 0 ∈ points m := by cases m <;> decide

private theorem selections (m : Model) : ∀ j : Fin (dim m),
    selection ((points m).headD 0) ((basisMasks m)[j.val]!) (points m) = 2^j.val := by
  cases m <;> decide

theorem coordinate_span (m : Model) (j : Fin (dim m)) : DifferenceSpan (points m) (2^j.val) := by
  rw [← selections m j]
  exact selection_in_span (anchors m) (points m) (fun _ h => h) _

theorem moments (m : Model) :
    (monomials (dim m) 3).all (fun k => (points m).countP (fun p => p &&& k == k) % 2 == 0)
      = true := by cases m <;> decide

theorem certified_profile (m : Model) : profileOf (dim m) (points m) = expected m := by
  cases m <;> decide

theorem profile_distinguishes (m m' : Model)
    (h : profileOf (dim m) (points m) = profileOf (dim m') (points m')) : m = m' := by
  rw [certified_profile,certified_profile] at h
  cases m <;> cases m' <;> first | rfl | contradiction

private theorem direction_nonzero (m : Model) : bits (dim m) (direction m) ≠ origin (dim m) := by
  cases m <;> decide

theorem single_pair (m : Model) :
    pairSum (dim m) (indicator (dim m) (points m)) (bits (dim m) (direction m)) = 1 := by
  cases m <;> decide

/-- Embed an odd support in a coordinate flat with k extra ambient coordinates.
The even coefficients of an integer spectrum may still occur anywhere. -/
def extend {n} : (k : Nat) → (Cube n → Int) → Cube (n+k) → Int
  | 0, s => s
  | k+1, s => fun p => if p.1 then 0 else extend k s p.2

def liftDirection {n} : (k : Nat) → Cube n → Cube (n+k)
  | 0, d => d
  | k+1, d => (false,liftDirection k d)

private theorem corr_zero (n) (d : Cube n) :
    corr n (fun _ => 0) (fun _ => 0) d = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => obtain ⟨b,d⟩ := d; simp [corr,ih]

private theorem pair_zero (n) (d : Cube n) : pairSum n (fun _ => 0) d = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => obtain ⟨b,d⟩ := d; cases b <;> simp [pairSum,ih,corr_zero]

theorem pair_extend {n} (k) (s : Cube n → Int) (d : Cube n) :
    pairSum (n+k) (extend k s) (liftDirection k d) = pairSum n s d := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [liftDirection,extend,pairSum,pair_zero] using ih

private theorem lift_nonzero {n} (k) (d : Cube n) (h : d ≠ origin n) :
    liftDirection k d ≠ origin (n+k) := by
  induction k with
  | zero => exact h
  | succ k ih => intro e; exact ih (congrArg Prod.snd e)

/-- The obstruction survives an arbitrary ambient codimension and a witnessed
affine change of coordinates. No condition is imposed on the even coefficients. -/
theorem excludes_in_coordinates (m : Model) (k : Nat) (c : Coordinates (dim m+k))
    (f : Cube (dim m+k) → Int) (a : Int)
    (hodd : ∀ t, f (c.position t) % 2 = extend k (indicator (dim m) (points m)) t) :
    ¬ ∀ x, walsh (dim m+k) f x * walsh (dim m+k) f x = a := by
  intro flat
  let g := fun t => f (c.position t)
  have hg (x) : walsh _ g x * walsh _ g x = a := by
    dsimp only [g]; rw [walsh_reindex]
    rcases c.isSign x with hs | hs <;> simpa [hs,Int.neg_mul,Int.mul_neg] using flat (c.dual x)
  have eq : (fun t => g t % 2) = extend k (indicator (dim m) (points m)) := funext hodd
  have he := odd_pairs_even _ g a hg _ (lift_nonzero k _ (direction_nonzero m))
  rw [eq,pair_extend,single_pair] at he
  omega

end Walsh64.Intermediate
