import Walsh64.WeightTwentyEightLabels
import Walsh64.WeightTwentyEightLiftRank

namespace Walsh64.WeightTwentyEight

open CapHigh PlaneRank WeightTwentyEightLabels

private theorem xor_comm (n) (a b : Cube n) : vxor n a b = vxor n b a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a,x⟩ := a; obtain ⟨b,y⟩ := b
    simp [vxor,Bool.xor_comm,ih x y]

private theorem xor_assoc (n) (a b c : Cube n) :
    vxor n (vxor n a b) c = vxor n a (vxor n b c) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a,x⟩ := a; obtain ⟨b,y⟩ := b; obtain ⟨c,z⟩ := c
    simp [vxor,Bool.xor_assoc,ih x y z]

/-- Construct quotient labels from a genuine affine-flat slice. The
positive label weights are half the populations of the opposite fibers. -/
theorem label_data {n} (g : Cube n → Int) (u : Cube n) (s : Int) (sg : s=1 ∨ s= -1)
    (af : CapTwentyFour.AffineFlat (slice n g u s) 3)
    (big : oddWeight (slice n g u (-s))=20)
    (count : ∀ w, let j := total n (fun t => slice n g u s (vxor n w t)%2 * (slice n g u (-s) t%2))
      j=0 ∨ j=2 ∨ j=6) :
    ∃ (p : Cube n) (U : List (Cube n)) (μ : Cube (SpanQuotient.normals U).length → Int),
      rank U = 3 ∧
      (∀ t, slice n g u s t%2=1 → SpanQuotient.proj U t=SpanQuotient.proj U p) ∧
      (∀ z, μ z=0 ∨ μ z=1 ∨ μ z=3) ∧ total _ μ=10 ∧
      (∀ z, push (SpanQuotient.proj U) (fun t => slice n g u (-s) t%2) z=2*μ z) ∧
      (∀ t ∈ foldOddSupport g, SpanQuotient.proj U t=SpanQuotient.proj U p ∨
        SpanQuotient.proj U t ∈ foldSupport μ) := by
  let A := slice n g u s
  let B := slice n g u (-s)
  obtain ⟨p,U,dim,flat⟩ := af
  let tag := SpanQuotient.proj U
  have same (t q : Cube n) : tag t=tag q ↔ InSpan U (vxor n t q) := by
    rw [←SpanQuotient.kernel,SpanQuotient.linear,xor_origin_iff]
  have one (t) (h : A t%2=1) : tag t=tag p := ((same p t).mpr ((flat t).mp h)).symm
  have translated (q t : Cube n) : A (vxor n (vxor n p q) t) % 2=1 ↔ tag t=tag q := by
    rw [flat,xor_assoc,xor_twice,xor_comm n q t,same]
  let coeff := push tag (fun t => B t%2)
  have options (z) : coeff z=0 ∨ coeff z=2 ∨ coeff z=6 := by
    by_cases reached : ∃ q, tag q=z
    · obtain ⟨q,rfl⟩ := reached
      have term (t) : A (vxor n (vxor n p q) t)%2 * (B t%2) =
          if tag t=tag q then B t%2 else 0 := by
        by_cases e : tag t=tag q
        · simp [e,(translated q t).mpr e]
        · have h : A (vxor n (vxor n p q) t)%2 ≠ 1 := fun v => e ((translated q t).mp v)
          have zero : A (vxor n (vxor n p q) t)%2 = 0 := by omega
          simp [zero,e]
      have c := count (vxor n p q)
      change total n (fun t => A (vxor n (vxor n p q) t)%2*(B t%2))=0 ∨
        total n (fun t => A (vxor n (vxor n p q) t)%2*(B t%2))=2 ∨
        total n (fun t => A (vxor n (vxor n p q) t)%2*(B t%2))=6 at c
      rwa [funext term] at c
    · left
      have miss (t) : tag t ≠ z := fun e => reached ⟨t,e⟩
      simpa [coeff,push,miss] using total_zero n
  let μ := fun z => coeff z / 2
  have shape (z) : μ z=0 ∨ μ z=1 ∨ μ z=3 := by dsimp only [μ]; rcases options z with h|h|h <;> omega
  have mass (z) : coeff z=2*μ z := by dsimp only [μ]; rcases options z with h|h|h <;> omega
  have sum := push_total tag (fun t => B t%2)
  change total _ coeff = oddWeight B at sum
  rw [funext mass,total_mul] at sum
  change oddWeight B=20 at big
  refine ⟨p,U,μ,dim,one,shape,by omega,mass,?_⟩
  intro t ht
  have odd := (mem_foldOddSupport _ _).mp ht
  by_cases side : character n t u=s
  · exact .inl (one t (by simpa [A,slice,side] using odd))
  · have sign := character_sign n t u
    have opposite : character n t u= -s := by omega
    have val : B t%2=1 := by simpa [B,slice,opposite] using odd
    have lo : total n (indicatorAt t) ≤ coeff (tag t) := by
      apply total_mono
      intro q; by_cases eq : q=t
      · subst q; simp [val,indicatorAt]
      · simp only [indicatorAt,if_neg eq]; split <;> omega
    rw [indicator_total] at lo
    right; apply (mem_foldSupport _ _).mpr
    have m := mass (tag t); intro z; rw [z] at m; omega

end Walsh64.WeightTwentyEight
