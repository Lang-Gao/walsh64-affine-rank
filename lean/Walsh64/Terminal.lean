import Walsh64.Fourier

namespace Walsh64
namespace Terminal

inductive Model where
  | join24 | row12 | row13 | row14 | quotientA | quotientB
  deriving DecidableEq, Repr

/-- Each mask encodes a square-free monomial, bit zero for variable one. -/
def variety (n : Nat) (masks : List Nat) : List Nat :=
  (List.range (2^n)).filter fun x =>
    (masks.countP (fun m => x &&& m == m)) % 2 == 1

def join (a b : List Nat) (dim : Nat) : List Nat :=
  a.map (fun x => 2*x) ++ b.map (fun y => 1 + 2^(dim+1)*y)

def threeFlats : List Nat :=
  List.range 16 ++ (List.range 16).map (fun a => 4096 + 16*a) ++
  (List.range 16).map (fun a => 8192 + 256*a)

/-- Project by the relation whose highest bit is at the indicated pivot. -/
def dropPivot (pivot rel x : Nat) : Nat :=
  let y := if x.testBit pivot then x ^^^ rel else x
  y % 2^pivot + 2^pivot * (y / 2^(pivot+1))

def points : Model → List Nat
  | .join24 => let b := variety 6 [3,12]; join b b 6
  | .row12 => join (List.range 16) (variety 8 [15,7,51,60]) 4
  | .row13 => join (List.range 16) (variety 8 [15,30,113]) 4
  | .row14 => join (List.range 16) (variety 8 [23,92,43,35]) 4
  | .quotientA => threeFlats.map (dropPivot 8 273)
  | .quotientB => threeFlats.map (dropPivot 12 4352)

def direction : Model → Nat
  | .join24 => 391 | .row12 => 225 | .row13 => 481 | .row14 => 737
  | .quotientA => 2048 | .quotientB => 257

def bits : (n : Nat) → Nat → Cube n
  | 0, _ => ()
  | n+1, x => (x.testBit 0, bits n (x/2))

/-- Binary trie lookup. At depth zero the retained prefix is a member iff
at least one point remains. Inputs here are below 2^13. -/
def indicator : (n : Nat) → List Nat → Cube n → Int
  | 0, xs, _ => if xs.isEmpty then 0 else 1
  | n+1, xs, (b,x) => indicator n ((xs.filter (fun a => a.testBit 0 == b)).map (·/2)) x

def support (m : Model) := indicator 13 (points m)
def offset (m : Model) := bits 13 (direction m)

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

theorem size_and_distinct (m : Model) :
    (points m).length = 48 ∧ (points m).Nodup ∧ (points m).all (· < 8192) = true := by
  cases m <;> decide

theorem nonzero (m : Model) : offset m ≠ origin 13 := by
  cases m <;> decide

theorem single_pair (m : Model) : pairSum 13 (support m) (offset m) = 1 := by
  cases m <;> decide

/-- No integer coefficients with one of these odd supports have constant
squared Walsh transform, regardless of their signs and even positions. -/
theorem excludes (m : Model) (f : Cube 13 → Int)
    (hodd : ∀ x, f x % 2 = support m x) (a : Int) :
    ¬ (∀ x, walsh 13 f x * walsh 13 f x = a) := by
  intro flat
  have h := odd_pairs_even 13 f a flat (offset m) (nonzero m)
  rw [show (fun t => f t % 2) = support m from funext hodd, single_pair] at h
  omega

end Terminal
end Walsh64
