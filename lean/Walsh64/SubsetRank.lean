import Walsh64.PlaneRank

namespace Walsh64.SubsetRank

open PlaneRank

/-- All subset sums. Equal sums retain their multiplicities, including
when the same vector occurs at several distinct positions. -/
def subsetSums {n} : List (Cube n) → List (Cube n)
  | [] => [origin n]
  | p :: xs => let tail := subsetSums xs; tail ++ tail.map (vxor n p)

/-- Number of subsets of positions with prescribed xor. -/
def bucket {n} (xs : List (Cube n)) (v : Cube n) : Nat :=
  ((subsetSums xs).filter (fun t => decide (t = v))).length

private theorem toggle {n} (p t v : Cube n) : vxor n p t = v ↔ t = vxor n p v := by
  constructor
  · intro h
    simpa only [xor_twice] using congrArg (vxor n p) h
  · rintro rfl
    exact xor_twice _ _ _

private theorem map_count {n} (p v : Cube n) (ts : List (Cube n)) :
    ((ts.map (vxor n p)).filter (fun t => decide (t = v))).length =
      (ts.filter (fun t => decide (t = vxor n p v))).length := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    by_cases h : t = vxor n p v
    · have he := (toggle p t v).mpr h
      simp [List.filter_cons,h,he,ih,xor_twice]
    · have he := mt (toggle p t v).mp h
      simp [List.filter_cons,h,he,ih,xor_twice]

theorem bucket_cons {n} (p : Cube n) (xs : List (Cube n)) (v : Cube n) :
    bucket (p :: xs) v = bucket xs v + bucket xs (vxor n p v) := by
  simp only [bucket,subsetSums,List.filter_append,List.length_append,map_count]

theorem bucket_span {n} (xs : List (Cube n)) (v : Cube n) :
    0 < bucket xs v → InSpan xs v := by
  induction xs generalizing v with
  | nil =>
    intro h
    by_cases he : origin n = v
    · exact he ▸ InSpan.zero
    · simp [bucket,subsetSums,he] at h
  | cons p xs ih =>
    rw [bucket_cons]
    intro h
    have extend {t} (ht : InSpan xs t) : InSpan (p :: xs) t :=
      span_of (fun x hx => .point (by simp [hx])) ht
    by_cases hv : 0 < bucket xs v
    · exact extend (ih v hv)
    · have ht : InSpan (p :: xs) (vxor n p v) := extend (ih _ (by omega))
      have hp : InSpan (p :: xs) p := .point (by simp)
      simpa only [xor_twice] using InSpan.add hp ht

private theorem bucket_zero {n} (xs : List (Cube n)) (v : Cube n)
    (hv : ¬ InSpan xs v) : bucket xs v = 0 := by
  have := mt (bucket_span xs v) hv
  omega

/-- Every attainable sum has precisely the same fiber size. -/
theorem bucket_mass {n} (xs : List (Cube n)) (v : Cube n) (hv : InSpan xs v) :
    bucket xs v * 2 ^ rank xs = 2 ^ xs.length := by
  classical
  induction xs generalizing v with
  | nil =>
    have mem := (mem_elements [] v).mpr hv
    have he : v = origin n := by simpa [elements] using mem
    subst v
    simp [bucket,subsetSums,rank]
  | cons p xs ih =>
    rw [bucket_cons,rank_cons,List.length_cons,Nat.pow_succ]
    by_cases hp : InSpan xs p
    · have old : InSpan xs v := span_of (fun t ht => by
        rcases List.mem_cons.mp ht with rfl | h
        · exact hp
        · exact .point h) hv
      have toggled := InSpan.add hp old
      simp only [if_pos hp,Nat.add_zero,Nat.add_mul,ih v old,ih _ toggled,Nat.mul_two]
    · simp only [if_neg hp,Nat.pow_succ,← Nat.mul_assoc]
      by_cases ho : InSpan xs v
      · have hneg : ¬ InSpan xs (vxor n p v) := fun h =>
          hp (by simpa only [xor_sandwich] using InSpan.add ho h)
        rw [bucket_zero xs _ hneg,Nat.add_zero,ih _ ho]
      · have ht := (split_span hv).resolve_left ho
        rw [bucket_zero xs _ ho,Nat.zero_add,ih _ ht]

theorem bucket_le {n} (xs : List (Cube n)) (v : Cube n) :
    bucket xs v * 2 ^ rank xs ≤ 2 ^ xs.length := by
  classical
  by_cases hv : InSpan xs v
  · simp only [bucket_mass xs v hv, Nat.le_refl]
  · simp [bucket_zero xs v hv]

def xorAll {n} : List (Cube n) → Cube n
  | [] => origin n
  | p :: ps => vxor n p (xorAll ps)

theorem xorAll_span {n} (xs : List (Cube n)) : InSpan xs (xorAll xs) := by
  induction xs with
  | nil => exact .zero
  | cons p ps ih =>
    exact .add (.point (by simp)) (span_of (fun _ ht => .point (by simp [ht])) ih)

private theorem adjoin_le {n} (xs E : List (Cube n)) :
    rank (xs ++ E) ≤ rank E + xs.length := by
  classical
  induction xs with
  | nil => simp
  | cons p xs ih =>
    rw [List.cons_append,rank_cons,List.length_cons]
    split <;> omega

/-- If the xor of the new, nonempty block lies in the old span, at
least one of the putative new dimensions is redundant. -/
theorem rank_append_dep {n} (E P : List (Cube n)) (hp : P ≠ [])
    (relation : InSpan E (xorAll P)) : rank (E ++ P) + 1 ≤ rank E + P.length := by
  classical
  cases P with
  | nil => exact False.elim (hp rfl)
  | cons p ps =>
    have rel : InSpan (ps ++ E) (vxor n p (xorAll ps)) :=
      span_of (fun _ h => .point (List.mem_append_right _ h)) relation
    have tailIn : InSpan (ps ++ E) (xorAll ps) :=
      span_of (fun _ h => .point (List.mem_append_left _ h)) (xorAll_span ps)
    have headIn : InSpan (ps ++ E) p := by
      simpa only [xor_sandwich] using InSpan.add tailIn rel
    have incl : rank (E ++ p :: ps) ≤ rank (ps ++ E) := by
      apply rank_mono
      intro x hx
      rcases List.mem_append.mp hx with h | h
      · exact .point (List.mem_append_right _ h)
      · rcases List.mem_cons.mp h with rfl | h
        · exact headIn
        · exact .point (List.mem_append_left _ h)
    have h := adjoin_le ps E
    simp only [List.length_cons]
    omega

end Walsh64.SubsetRank
