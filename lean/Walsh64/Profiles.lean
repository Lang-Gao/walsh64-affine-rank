import Walsh64.Terminal

namespace Walsh64.Terminal

/-- One entry for each unordered pair of positions. -/
def differences : List Nat → List Nat
  | [] => []
  | p::ps => ps.map (fun q => p ^^^ q) ++ differences ps

/-- Occupied leaves of the thirteen-bit radix partition give the
multiplicities of the represented differences. -/
private def bins : Nat → List Nat → List Nat
  | 0, xs => if xs.isEmpty then [] else [xs.length]
  | n+1, xs => if xs.isEmpty then [] else
      bins n ((xs.filter (fun x => !(x.testBit 0))).map (·/2)) ++
      bins n ((xs.filter (fun x => x.testBit 0)).map (·/2))

def profileOf (n : Nat) (xs : List Nat) : List (Nat × Nat) :=
  let counts := bins n (differences xs)
  (List.range (counts.foldl max 0 + 1)).filterMap fun k =>
    let c := counts.count k
    if c = 0 then none else some (k,c)

def profile (m : Model) := profileOf 13 (points m)

def expected : Model → List (Nat × Nat)
  | .join24 => [(1,576),(4,120),(12,6)]
  | .row12 => [(1,512),(4,112),(8,15),(16,3)]
  | .row13 => [(1,512),(2,128),(8,43),(16,1)]
  | .row14 => [(1,512),(2,128),(4,48),(8,19),(16,1)]
  | .quotientA => [(1,768),(8,45)]
  | .quotientB => [(1,735),(2,16),(8,44),(9,1)]

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem certified_profile (m : Model) : profile m = expected m := by
  cases m <;> decide

theorem profile_distinguishes (m m' : Model) (he : profile m = profile m') : m = m' := by
  rw [certified_profile, certified_profile] at he
  cases m <;> cases m' <;> first | rfl | contradiction

end Walsh64.Terminal
