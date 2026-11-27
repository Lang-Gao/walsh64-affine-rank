import Walsh64.AffineEquivalence

namespace Walsh64

/-- An injective binary linear map. The source and target may have
different dimensions. -/
structure LinearEmbedding (m n : Nat) where
  map : Cube m → Cube n
  add : ∀ p q, map (vxor m p q) = vxor n (map p) (map q)
  inj : ∀ {p q}, map p = map q → p=q

namespace LinearEmbedding

open PlaneCoordinates (cubePerm xorC xorA xor0)

private theorem card (n) : (cubeList n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [cubeList,ih,Nat.pow_succ]; omega

private theorem outside {m n} (e : LinearEmbedding m n) (lt : m < n) :
    ∃ v, ∀ p, e.map p ≠ v := by
  apply Classical.byContradiction; intro no
  have cover (v : Cube n) (_ : v ∈ cubeList n) : v ∈ (cubeList m).map e.map := by
    apply Classical.byContradiction; intro hm
    exact no ⟨v,fun p eq => hm (List.mem_map.mpr ⟨p,cube_mem m p,eq⟩)⟩
  have h := length_bound _ _ (cube_nodup n) cover
  rw [List.length_map,card,card] at h
  have j := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h
  omega

private theorem commute {n} (a b c : Cube n) :
    vxor n a (vxor n b c) = vxor n b (vxor n a c) := by
  rw [←xorA,xorC n a b,xorA]

private theorem cancelDouble {n} (a b c : Cube n) :
    vxor n (vxor n a b) (vxor n a c) = vxor n b c := by
  rw [xorC n a b,xorA,xor_twice]

private def adjoin {m n} (e : LinearEmbedding m n) (v : Cube n)
    (outside : ∀ p, e.map p ≠ v) : LinearEmbedding (m+1) n where
  map := fun p => if p.1 then vxor n v (e.map p.2) else e.map p.2
  add := by
    rintro ⟨b,p⟩ ⟨d,q⟩
    cases b <;> cases d <;> simp only [vxor,Bool.false_xor,Bool.xor_false,Bool.xor_self,
      Bool.false_eq_true,↓reduceIte,e.add]
    · rw [commute]
    · rw [xorA]
    · rw [cancelDouble]
  inj := by
    have sep (s t) (h : e.map s = vxor n v (e.map t)) : False := by
      apply outside (vxor m s t)
      rw [e.add,h,xorA,(xor_origin_iff n _ _).mpr rfl,xor0]
    rintro ⟨b,p⟩ ⟨d,q⟩ h
    cases b <;> cases d <;> simp only [Bool.false_eq_true,↓reduceIte] at h
    · rw [e.inj h]
    · exact (sep _ _ h).elim
    · exact (sep _ _ h.symm).elim
    · have eq : e.map p = e.map q := by simpa only [xor_twice] using congrArg (vxor n v) h
      rw [e.inj eq]

/-- Complete any injection from a coordinate subspace to an injection
on k further coordinates, agreeing on the original subspace. -/
theorem extend {m n} (e : LinearEmbedding m n) (k) (le : m+k ≤ n) :
    ∃ g : LinearEmbedding (m+k) n, ∀ p, g.map (Intermediate.liftDirection k p) = e.map p := by
  induction k with
  | zero => exact ⟨e,fun _ => rfl⟩
  | succ k ih =>
    obtain ⟨f,hf⟩ := ih (by omega)
    obtain ⟨v,hv⟩ := outside f (by omega)
    exact ⟨adjoin f v hv,fun p => hf p⟩

private noncomputable def toIso {n} (f : LinearEmbedding n n) (shift : Cube n) : AffineIso n :=
  let onto := fun p => (List.mem_map.mp ((cubePerm f.map (fun _ _ => f.inj)).symm.mem_iff.mp (cube_mem n p)))
  { linear := f.map
    inverse := fun p => Classical.choose (onto p)
    additive := f.add
    left_inv := fun p => f.inj (Classical.choose_spec (onto (f.map p))).2
    right_inv := fun p => (Classical.choose_spec (onto p)).2
    shift := shift }

/-- Any affine embedding of an m-cube in an (m+k)-cube extends to an
ambient affine automorphism after standard zero-padding of the source. -/
theorem complete {m k} (e : LinearEmbedding m (m+k)) (shift : Cube (m+k)) :
    ∃ g : AffineIso (m+k), ∀ p, g.position (Intermediate.liftDirection k p) =
      vxor (m+k) shift (e.map p) := by
  obtain ⟨f,eq⟩ := e.extend k (Nat.le_refl _)
  exact ⟨toIso f shift,fun p => congrArg (vxor (m+k) shift) (eq p)⟩

end LinearEmbedding

/-- An intrinsic representative in its own affine coordinates, embedded
in a possibly larger cube. Only its nonzero support must be in the image. -/
def EmbeddedRepresentative {m n} (s : Cube n → Int) (t : Cube m → Int) : Prop :=
  ∃ (e : LinearEmbedding m n) (shift : Cube n),
    (∀ p, s (vxor n shift (e.map p)) = t p) ∧
    (∀ p, s p ≠ 0 → ∃ q, vxor n shift (e.map q) = p)

namespace EmbeddedRepresentative

private theorem on {m} (k) (t : Cube m → Int) (p) :
    Intermediate.extend k t (Intermediate.liftDirection k p) = t p := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

private theorem covered {m} (k) (t : Cube m → Int) (p)
    (h : Intermediate.extend k t p ≠ 0) : ∃ q, Intermediate.liftDirection k q = p := by
  induction k with
  | zero => exact ⟨p,rfl⟩
  | succ k ih =>
    obtain ⟨b,p⟩ := p
    cases b
    · obtain ⟨q,hq⟩ := ih p h
      exact ⟨q,congrArg (fun u => (false,u)) hq⟩
    · simp [Intermediate.extend] at h

theorem equivalent {m k} {s : Cube (m+k) → Int} {t : Cube m → Int}
    (h : EmbeddedRepresentative s t) : AffinelyEquivalent s (Intermediate.extend k t) := by
  obtain ⟨e,b,values,supp⟩ := h
  obtain ⟨g,eq⟩ := e.complete b
  refine ⟨g,fun p => ?_⟩
  by_cases yes : ∃ q, Intermediate.liftDirection k q = p
  · obtain ⟨q,rfl⟩ := yes
    rw [eq,values,on]
  · have l : s (g.position p) = 0 := by
      apply Classical.byContradiction; intro bad
      obtain ⟨q,hq⟩ := supp _ bad
      exact yes ⟨q,g.position_injective ((eq q).trans hq)⟩
    have r : Intermediate.extend k t p = 0 := by
      apply Classical.byContradiction; intro bad
      exact yes (covered k t p bad)
    exact l.trans r.symm

theorem coordinates {m k} {s : Cube (m+k) → Int} {t : Cube m → Int}
    (h : EmbeddedRepresentative s t) :
    ∃ c : Coordinates (m+k), ∀ p, s (c.position p) = Intermediate.extend k t p :=
  h.equivalent.coordinates

end EmbeddedRepresentative

end Walsh64
