import Walsh64.OddRankEndpoint

namespace Walsh64.OddRankInduction

open CapHigh PlaneRank

def Weights (w : Nat) : Prop := w=32 ∨ w=36 ∨ w=40 ∨ w=44 ∨ w=48

/-- A small positive difference in a set of sufficiently large affine rank. -/
def SmallDirection : Prop :=
  ∀ {n} (g : Cube n → Int) (w : Nat), Weights w → oddWeight g = w →
    w/4+1 < hRank (foldOddSupport g) →
    ∃ d, d ≠ origin n ∧ 0 < pairSum n (fun t => g t%2) d ∧ pairSum n (fun t => g t%2) d < 8

/-- Both the exact odd weight and the maximal rank loss in a short fold. -/
def ShortFold : Prop :=
  ∀ {n} (g : Cube (n+1) → Int), Flat64 (n+1) g →
  ∀ (d : Cube (n+1)), d ≠ origin (n+1) →
  ∀ j : Int, pairSum (n+1) (fun t => g t%2) d = j → (j=2 ∨ j=4 ∨ j=6) →
  ∃ h : Cube n → Int, Flat64 n h ∧ oddWeight h = oddWeight g - 2*j ∧
    hRank (foldOddSupport g) ≤ hRank (foldOddSupport h) + j.toNat/2

private theorem shift_origin {n} (g : Cube n → Int) (flat : Flat64 n g) :
    ∃ v, Divisible 16 v ∧ oddWeight v = oddWeight g ∧ foldOddSupport v = foldOddSupport g := by
  let v := fun t => g t - spike n 8 t
  have eq (t) : v t%2 = g t%2 := by
    by_cases e : t = origin n
    · subst t; simp only [v,spike_origin]; omega
    · simp only [v,spike_off _ _ _ e,Int.sub_zero]
  refine ⟨v,?_,congrArg (total n) (funext eq),?_⟩
  · intro x
    change walsh n (fun t => g t - spike n 8 t) x % 16 = 0
    rw [walsh_sub,walsh_spike]
    rcases signs_of_square _ (flat x) with w|w <;> rw [w] <;> decide
  · simp only [foldOddSupport,eq]

theorem sector_rank (small : SmallDirection) (folding : ShortFold) (n : Nat)
    (g : Cube n → Int) (flat : Flat64 n g) (w : Nat)
    (sector : Weights w) (wt : oddWeight g = w) :
    hRank (foldOddSupport g) ≤ w/4+1 := by
  induction n generalizing w with
  | zero =>
    change g () % 2 = w at wt
    unfold Weights at sector
    omega
  | succ n ih =>
    apply Classical.byContradiction
    intro bad
    obtain ⟨d,hd,pos,lim⟩ := small _ w sector wt (by omega)
    let j := pairSum (n+1) (fun t => g t%2) d
    have even := odd_pairs_even (n+1) g 64 flat d hd
    have cases : j=2 ∨ j=4 ∨ j=6 := by dsimp [j]; omega
    obtain ⟨h,fh,hw,rank⟩ := folding g flat d hd j rfl cases
    have next : oddWeight h = (w:Int)-2*j := hw.trans (by rw [wt])
    obtain ⟨v,div,weight,support⟩ := shift_origin h fh
    have base20 := no_twenty n v div
    have base24 (e : oddWeight h=24) : hRank (foldOddSupport h) ≤ 7 :=
      WeightTwentyFour.flat_rank_of_twenty_four h fh e
    have base28 (e : oddWeight h=28) : hRank (foldOddSupport h) ≤ 8 := by
      rw [←support]
      exact WeightTwentyEight.rank_of_twenty_eight v div (weight.trans e)
    have lo : 20 ≤ oddWeight h := by unfold Weights at sector; omega
    by_cases first : oddWeight h = 24
    · have := base24 first; unfold Weights at sector; omega
    by_cases second : oddWeight h = 28
    · have := base28 second; unfold Weights at sector; omega
    let u := (oddWeight h).toNat
    have eu : oddWeight h = (u:Int) := by dsimp [u]; omega
    have su : Weights u := by unfold Weights at sector ⊢; omega
    have rec := ih h fh u su eu
    unfold Weights at sector su
    omega

theorem flat_odd_rank (small : SmallDirection) (folding : ShortFold) : OddRankEndpoint.FlatOddRank := by
  intro n g flat w wt sector
  have e : w = (w.toNat:Int) := by omega
  have k := sector_rank small folding n g flat w.toNat (by unfold Weights; omega) (wt.trans e)
  omega

end Walsh64.OddRankInduction
