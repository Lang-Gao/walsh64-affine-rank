import Walsh64.CapMiddle
import Walsh64.PlaneCoordinates

namespace Walsh64

/-- An affine automorphism of the binary frequency cube, specified only
by its translation and an invertible additive map on frequencies. -/
structure AffineIso (n : Nat) where
  linear : Cube n → Cube n
  inverse : Cube n → Cube n
  additive : ∀ p q, linear (vxor n p q) = vxor n (linear p) (linear q)
  left_inv : ∀ p, inverse (linear p) = p
  right_inv : ∀ p, linear (inverse p) = p
  shift : Cube n

namespace AffineIso

open PlaneCoordinates (cubePerm charSum xorC xorA xor0)

def position {n} (e : AffineIso n) (p : Cube n) := vxor n e.shift (e.linear p)

theorem linear_injective {n} (e : AffineIso n) {p q} (h : e.linear p = e.linear q) : p=q := by
  simpa only [e.left_inv] using congrArg e.inverse h

theorem inverse_add {n} (e : AffineIso n) (p q) :
    e.inverse (vxor n p q) = vxor n (e.inverse p) (e.inverse q) := by
  apply e.linear_injective
  rw [e.right_inv,e.additive,e.right_inv,e.right_inv]

theorem linear_perm {n} (e : AffineIso n) :
    ((cubeList n).map e.linear).Perm (cubeList n) :=
  cubePerm _ (fun _ _ => e.linear_injective)

theorem position_injective {n} (e : AffineIso n) {p q} (h : e.position p = e.position q) : p=q := by
  apply e.linear_injective
  simpa only [position,xor_twice] using congrArg (vxor n e.shift) h

theorem position_perm {n} (e : AffineIso n) :
    ((cubeList n).map e.position).Perm (cubeList n) :=
  cubePerm _ (fun _ _ => e.position_injective)

theorem position_xor {n} (e : AffineIso n) (p q) :
    vxor n (e.position p) (e.position q) = e.linear (vxor n p q) := by
  rw [position,position,xorC n e.shift (e.linear p),xorA,xor_twice,e.additive]

def refl (n : Nat) : AffineIso n :=
  ⟨id,id,fun _ _ => rfl,fun _ => rfl,fun _ => rfl,origin n⟩

theorem position_refl {n} (x : Cube n) : (refl n).position x = x :=
  (xorC n (origin n) x).trans (xor0 n x)

def symm {n} (e : AffineIso n) : AffineIso n :=
  ⟨e.inverse,e.linear,e.inverse_add,e.right_inv,e.left_inv,e.inverse e.shift⟩

theorem position_symm {n} (e : AffineIso n) (p) : e.position (e.symm.position p) = p := by
  simp only [position,symm,e.additive,e.right_inv,xor_twice]

def comp {n} (e g : AffineIso n) : AffineIso n where
  linear := fun p => e.linear (g.linear p)
  inverse := fun p => g.inverse (e.inverse p)
  additive := by intro p q; rw [g.additive,e.additive]
  left_inv := by intro p; rw [e.left_inv,g.left_inv]
  right_inv := by intro p; rw [g.right_inv,e.right_inv]
  shift := e.position g.shift

theorem position_comp {n} (e g : AffineIso n) (p) :
    (e.comp g).position p = e.position (g.position p) := by
  simp only [comp,position,e.additive,xorA]

/-- The dual map and translation phases are consequences of the affine
automorphism; the external classification does not have to supply them. -/
noncomputable def coordinates {n} (e : AffineIso n) : Coordinates n :=
  let dual := fun x => Classical.choose (CapMiddle.pull_character e.inverse e.inverse_add x)
  { position := e.position
    dual := dual
    phase := fun x => character n e.shift (dual x)
    isSign := fun x => character_sign _ _ _
    perm := e.position_perm
    law := by
      intro p x
      have h := Classical.choose_spec (CapMiddle.pull_character e.inverse e.inverse_add x) (e.linear p)
      change character n (e.linear p) (dual x) = _ at h
      rw [e.left_inv] at h
      rw [position,charSum,h]
      rcases character_sign n e.shift (dual x) with pos|neg
      · simp [pos]
      · simp [neg] }

theorem walsh_position {n} (e : AffineIso n) (f : Cube n → Int) (x) :
    walsh n (fun p => f (e.position p)) x =
      e.coordinates.phase x * walsh n f (e.coordinates.dual x) := walsh_reindex n e.coordinates f x

end AffineIso

/-- Equivalence of two labelled subsets under an ordinary affine frequency
automorphism. No data in the dual space occur in this relation. -/
def AffinelyEquivalent {n} (s t : Cube n → Int) : Prop :=
  ∃ e : AffineIso n, ∀ p, s (e.position p) = t p

namespace AffinelyEquivalent

theorem refl {n} (s : Cube n → Int) : AffinelyEquivalent s s :=
  ⟨AffineIso.refl n,fun p => congrArg s (AffineIso.position_refl p)⟩

theorem symm {n s t} (h : @AffinelyEquivalent n s t) : AffinelyEquivalent t s := by
  obtain ⟨e,eq⟩ := h
  exact ⟨e.symm,fun p => (eq _).symm.trans (congrArg s (e.position_symm p))⟩

theorem trans {n s t u} (h : @AffinelyEquivalent n s t) (j : AffinelyEquivalent t u) :
    AffinelyEquivalent s u := by
  obtain ⟨e,eq⟩ := h; obtain ⟨g,gq⟩ := j
  exact ⟨e.comp g,fun p => by rw [AffineIso.position_comp,eq,gq]⟩

theorem coordinates {n s t} (h : @AffinelyEquivalent n s t) :
    ∃ c : Coordinates n, ∀ p, s (c.position p) = t p := by
  obtain ⟨e,eq⟩ := h
  exact ⟨e.coordinates,eq⟩

end AffinelyEquivalent

end Walsh64
