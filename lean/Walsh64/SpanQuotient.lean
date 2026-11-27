import Walsh64.PlaneRank

namespace Walsh64.SpanQuotient

open PlaneRank

private theorem char_add (n) (p q y : Cube n) :
    character n (vxor n p q) y = character n p y * character n q y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a,p⟩ := p; obtain ⟨b,q⟩ := q; obtain ⟨c,y⟩ := y
    cases a <;> cases b <;> cases c <;> simp [vxor,character,ih,Int.neg_mul,Int.mul_neg]

/-- Coordinates record every character trivial on the specified generators. -/
def normals {n} (U : List (Cube n)) : List (Cube n) :=
  (cubeList n).filter fun y => U.all (fun t => decide (character n t y = 1))

private theorem mem_normals {n} (U : List (Cube n)) (y) :
    y ∈ normals U ↔ ∀ t ∈ U, character n t y = 1 := by
  simp [normals,cube_mem,List.all_eq_true]

def encode {n} : (ys : List (Cube n)) → Cube n → Cube ys.length
  | [], _ => ()
  | y::ys, t => (decide (character n t y = -1), encode ys t)

def proj {n} (U : List (Cube n)) (t : Cube n) : Cube (normals U).length := encode (normals U) t

theorem linear {n} (U : List (Cube n)) (t w : Cube n) :
    proj U (vxor n t w) = vxor (normals U).length (proj U t) (proj U w) := by
  have general (ys : List (Cube n)) :
      encode ys (vxor n t w) = vxor ys.length (encode ys t) (encode ys w) := by
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      rcases character_sign n t y with ht|ht <;> rcases character_sign n w y with hw|hw <;>
        simp [encode,List.length_cons,vxor,char_add,ht,hw,ih]
  exact general _

private theorem encode_zero {n} (ys : List (Cube n)) (t) :
    encode ys t = origin ys.length ↔ ∀ y ∈ ys, character n t y = 1 := by
  induction ys with
  | nil => simp [encode,origin]
  | cons y ys ih =>
    change @Eq (Bool × Cube ys.length) (decide (character n t y = -1),encode ys t) (false,origin ys.length) ↔ _
    rcases character_sign n t y with h|h <;> simp [h,Prod.mk.injEq,ih]

theorem kernel {n} (U : List (Cube n)) (t : Cube n) :
    proj U t = origin (normals U).length ↔ InSpan U t := by
  rw [proj,encode_zero]
  constructor
  · intro h; apply Classical.byContradiction; intro absent
    obtain ⟨y,on,off⟩ := separating U t absent
    have one := h y ((mem_normals U y).mpr on); omega
  · intro h y hy; exact char_on_span ((mem_normals U y).mp hy) h

private theorem liftImage {n k} (π : Cube n → Cube k)
    (lin : ∀ t w, π (vxor n t w) = vxor k (π t) (π w)) (xs : List (Cube n))
    {v : Cube k} (hv : InSpan (xs.map π) v) : ∃ t, InSpan xs t ∧ π t = v := by
  have zo : π (origin n) = origin k := by
    have eq := lin (origin n) (origin n)
    rwa [(xor_origin_iff _ _ _).mpr rfl,(xor_origin_iff _ _ _).mpr rfl] at eq
  induction hv with
  | zero => exact ⟨_,.zero,zo⟩
  | point mem => obtain ⟨t,ht,eq⟩ := List.mem_map.mp mem; exact ⟨t,.point ht,eq⟩
  | add _ _ ih jh =>
    obtain ⟨a,ha,rfl⟩ := ih; obtain ⟨b,hb,rfl⟩ := jh
    exact ⟨_,.add ha hb,lin _ _⟩

theorem preimage {n} (U xs : List (Cube n)) (t : Cube n)
    (hv : InSpan (xs.map (proj U)) (proj U t)) : InSpan (xs++U) t := by
  obtain ⟨v,hv,eq⟩ := liftImage (proj U) (linear U) xs hv
  have hkernel : InSpan U (vxor n v t) :=
    (kernel U _).mp ((linear U _ _).trans ((xor_origin_iff _ _ _).mpr eq))
  have a : InSpan (xs++U) v := span_of (fun _ ht => .point (List.mem_append_left _ ht)) hv
  have b : InSpan (xs++U) (vxor n v t) := span_of (fun _ ht => .point (List.mem_append_right _ ht)) hkernel
  simpa only [xor_twice] using InSpan.add a b

/-- Enlarging the kernel span costs at most the rank of the corresponding
projected points. The appended lists may have repetitions. -/
theorem rank_bound {n} (U xs : List (Cube n)) :
    rank (xs++U) ≤ rank U + rank (xs.map (proj U)) := by
  classical
  induction xs with
  | nil => simp [rank]
  | cons t xs ih =>
    simp only [List.cons_append,List.map_cons,rank_cons]
    by_cases present : InSpan (xs.map (proj U)) (proj U t)
    · rw [if_pos present,if_pos (preimage U xs t present)]; omega
    · rw [if_neg present]; split <;> omega

end Walsh64.SpanQuotient
