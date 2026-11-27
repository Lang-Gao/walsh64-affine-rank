import Walsh64.AffineEmbedding

namespace Walsh64.EvaluationCode

open PlaneCoordinates (xorC xorA xor0 charSum)

/-- A linear combination of the constant row and binary coordinate rows,
written as a sign character. Products of signs represent binary addition. -/
def Word {ι : Type} {m} (points : ι → Cube m) (w : ι → Int) : Prop :=
  ∃ (y : Cube m) (k : Int), (k=1 ∨ k= -1) ∧ ∀ i, w i = k * character m (points i) y

/-- Both generator matrices are indexed by the same columns after a
coordinate permutation. Equality of these predicates is equality of
the corresponding unital affine evaluation codes. -/
def EqualCodes {ι : Type} {m n} (p : ι → Cube m) (q : ι → Cube n) : Prop :=
  ∀ w, Word p w ↔ Word q w

private structure AffMap (m n : Nat) where
  lin : Cube m → Cube n
  add : ∀ p q, lin (vxor m p q) = vxor n (lin p) (lin q)
  shift : Cube n

private def AffMap.eval {m n} (a : AffMap m n) (p) := vxor n a.shift (a.lin p)

private def bit (a : Int) := decide (a = -1)

private theorem bit_mul (a b : Int) (ha : a=1 ∨ a= -1) (hb : b=1 ∨ b= -1) :
    bit (a*b) = (bit a ^^ bit b) := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> decide

private theorem head_bit {n} (p : Cube (n+1)) :
    bit (character (n+1) p (true,origin n)) = p.1 := by
  obtain ⟨b,t⟩ := p; cases b <;> simp [bit,character,char_at_origin]

private theorem coordinateMap {ι : Type} {m n} (p : ι → Cube m) (q : ι → Cube n)
    (rows : ∀ y, Word p (fun i => character n (q i) y)) :
    ∃ a : AffMap m n, ∀ i, a.eval (p i) = q i := by
  induction n with
  | zero => exact ⟨⟨fun _ => (),fun _ _ => rfl,()⟩,fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨tail,matchTail⟩ := ih (fun i => (q i).2) (fun y => by
      obtain ⟨x,k,sign,eq⟩ := rows (false,y)
      exact ⟨x,k,sign,fun i => by have z := eq i; cases h : q i with | mk b t =>
                                   simpa [h,character] using z⟩)
    obtain ⟨x,k,sign,head⟩ := rows (true,origin n)
    let a : AffMap m (n+1) := {
      lin := fun t => (bit (character m t x),tail.lin t)
      add := fun v w => by
        change (bit (character m (vxor m v w) x),tail.lin (vxor m v w)) =
          (bit (character m v x) ^^ bit (character m w x),vxor n (tail.lin v) (tail.lin w))
        rw [charSum,bit_mul _ _ (character_sign _ _ _) (character_sign _ _ _),tail.add]
      shift := (bit k,tail.shift) }
    refine ⟨a,fun i => Prod.ext ?_ (matchTail i)⟩
    change (bit k ^^ bit (character m (p i) x)) = (q i).1
    rw [←bit_mul k _ sign (character_sign _ _ _),←head,head_bit]

private theorem inCode {ι : Type} {m} (p : ι → Cube m) (y) : Word p (fun i => character m (p i) y) :=
  ⟨y,1,Or.inl rfl,fun _ => (Int.one_mul _).symm⟩

/-- If two unital evaluation codes agree after matching columns, the
column match comes from an affine injection whenever the source columns
affinely span their full cube. The target need not span its cube. -/
theorem affine_embedding {ι : Type} {m n} (p : ι → Cube m) (q : ι → Cube n)
    (full : ∀ y k, (∀ i, character m (p i) y = k) → y = origin m)
    (codes : EqualCodes p q) :
    ∃ (e : LinearEmbedding m n) (b : Cube n), ∀ i, vxor n b (e.map (p i)) = q i := by
  obtain ⟨f,eq⟩ := coordinateMap p q (fun y => (codes _).mpr (inCode q y))
  refine ⟨⟨f.lin,f.add,?_⟩,f.shift,eq⟩
  intro v w same
  apply Classical.byContradiction; intro diff
  obtain ⟨y,hy⟩ := separates m v w diff
  obtain ⟨u,k,sign,back⟩ := (codes _).mp (inCode p y)
  obtain ⟨z,pull⟩ := CapMiddle.pull_character f.lin f.add u
  change ∀ i, character m (p i) y = k * character n (q i) u at back
  have constant (i : ι) : character m (p i) (vxor m y z) = k * character n f.shift u := by
    rw [character_xor,back i,←eq i,AffMap.eval,charSum,←pull]
    rcases character_sign m (p i) z with hi|hi <;> rw [hi] <;> simp [Int.mul_neg]
  have yz := (xor_origin_iff m _ _).mp (full _ _ constant)
  exact hy (by rw [yz,pull,pull,same])

/-- Convert a row-space equivalence of homogeneous binary generator
matrices into the exact padded character coordinates of a catalogue
entry. The two lists of columns are represented by their common index
type and must enumerate the two binary supports. -/
theorem embeddedRepresentative {ι : Type} {m n} (s : Cube n → Int) (t : Cube m → Int)
    (p : ι → Cube m) (q : ι → Cube n)
    (ts : ∀ v, t v ≠ 0 ↔ ∃ i, p i = v) (ss : ∀ v, s v ≠ 0 ↔ ∃ i, q i = v)
    (entries : ∀ i, s (q i) = t (p i))
    (full : FullAffine m t) (codes : EqualCodes p q) : EmbeddedRepresentative s t := by
  obtain ⟨e,b,maps⟩ := affine_embedding p q (fun y k on => full y k (fun v hv => by
    obtain ⟨i,rfl⟩ := (ts v).mp hv
    exact on i)) codes
  refine ⟨e,b,?_,?_⟩
  · intro v
    by_cases nv : t v ≠ 0
    · obtain ⟨i,rfl⟩ := (ts v).mp nv
      rw [maps,entries]
    · have zero : s (vxor n b (e.map v)) = 0 := by
        apply Classical.byContradiction; intro yes
        obtain ⟨i,hi⟩ := (ss _).mp yes
        have same : p i = v := e.inj (by
          have a := congrArg (vxor n b) ((maps i).trans hi)
          simpa only [xor_twice] using a)
        exact nv ((ts v).mpr ⟨i,same⟩)
      simpa using zero.trans (Classical.byContradiction (fun ne => nv (fun h => ne h.symm)))
  · intro v hv
    obtain ⟨i,hi⟩ := (ss v).mp hv
    exact ⟨p i,(maps i).trans hi⟩

end Walsh64.EvaluationCode
