import Walsh64.Endpoint
import Walsh64.FoldFrame

namespace Walsh64.Endpoint

/-- The endpoint coordinates, in left-block, right-block, tag, selector order. -/
private def pack1 (p : Ambient 1) : Cube 2 := (p.2.2.1,p.2.2.2,())

private def pack2 (p : Ambient 2) : Cube 6 :=
  let a := pack1 p.1
  let b := pack1 p.2.1
  (a.1,a.2.1,b.1,b.2.1,p.2.2.1,p.2.2.2,())

private def pack (p : Ambient 3) : Cube 14 :=
  let a := pack2 p.1
  let b := pack2 p.2.1
  (a.1,a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2.1,a.2.2.2.2.2.1,
   b.1,b.2.1,b.2.2.1,b.2.2.2.1,b.2.2.2.2.1,b.2.2.2.2.2.1,p.2.2.1,p.2.2.2,())

private def unpack : Cube 14 → Ambient 3
  | (a,b,c,d,e,f,g,h,i,j,k,l,m,n,()) =>
    ((((),(),a,b),((),(),c,d),e,f),(((),(),g,h),((),(),i,j),k,l),m,n)

private theorem pack_unpack (x : Cube 14) : pack (unpack x) = x := rfl

private theorem sgn_xor (a b : Bool) : sgn (a ^^ b) = sgn a * sgn b := by
  cases a <;> cases b <;> decide

private theorem char_cons (n) (a b : Bool) (p x : Cube n) :
    character (n+1) (a,p) (b,x) = sgn (a && b) * character n p x := by
  cases a <;> cases b <;> simp [character,sgn]

private theorem char_base (p x : Cube 0) : character 0 p x = 1 := rfl
private theorem sgn_false : sgn false = 1 := rfl

private theorem dot_step (n) (p x : Ambient (n+1)) :
    dot (n+1) p x = (dot n p.1 x.1 ^^ dot n p.2.1 x.2.1 ^^
      (p.2.2.1 && x.2.2.1) ^^ (p.2.2.2 && x.2.2.2)) := rfl
private theorem dot_base (p x : Ambient 0) : dot 0 p x = false := rfl

private theorem char_pack (p x : Ambient 3) : character 14 (pack p) (pack x) = sgn (dot 3 p x) := by
  simp only [pack, pack2, pack1, char_cons, dot_step, dot_base, sgn_xor, sgn_false, char_base,
    Int.one_mul, Int.mul_one, Int.mul_assoc]

private abbrev Entry (n) := Cube n × Int

private def coeff {n} : List (Entry n) → Cube n → Int
  | [], _ => 0
  | (p,s)::ps, t => (if t = p then s else 0) + coeff ps t

private theorem walsh_term (n) (p x : Cube n) (s : Int) :
    walsh n (fun t => if t = p then s else 0) x = s * character n p x := by
  induction n with
  | zero => cases p; cases x; simp [walsh,character]
  | succ n ih =>
    obtain ⟨a,p⟩ := p
    obtain ⟨b,x⟩ := x
    have cut (u : Bool) : (fun t : Cube n => if ((u,t) : Cube (n+1)) = (a,p) then s else 0) =
        (if u = a then (fun t => if t = p then s else 0) else (fun _ => 0)) := by
      funext t
      have eq : (((u,t) : Cube (n+1)) = (a,p)) ↔ u = a ∧ t = p := Prod.mk.injEq .. ▸ Iff.rfl
      by_cases h : u = a <;> simp [eq,h]
    cases b <;> cases a <;> simp [walsh,character,cut,ih,walsh_zero,Int.mul_neg]

private theorem walsh_coeff {n} (ps : List (Entry n)) (x : Cube n) :
    walsh n (coeff ps) x = (ps.map (fun e => e.2 * character n e.1 x)).sum := by
  induction ps with
  | nil => exact walsh_zero n x
  | cons e ps ih =>
    obtain ⟨p,s⟩ := e
    change walsh n (fun t => (if t = p then s else 0) + coeff ps t) x = _
    rw [walsh_add,walsh_term,ih]; rfl

private theorem coeff_absent {n} (ps : List (Entry n)) (t : Cube n)
    (h : t ∉ ps.map Prod.fst) : coeff ps t = 0 := by
  induction ps with
  | nil => rfl
  | cons e ps ih =>
    obtain ⟨p,s⟩ := e
    simp only [List.map_cons,List.mem_cons,not_or] at h
    simp [coeff,h.1,ih h.2]

private def entries : List (Entry 14) := (allSlots 3).map fun j => (pack (freq 3 j), sgn (signBit 3 j))

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

private theorem entry_value (j : Slot 3) : coeff entries (pack (freq 3 j)) = sgn (signBit 3 j) := by
  have cert : (allSlots 3).all (fun s => coeff entries (pack (freq 3 s)) == sgn (signBit 3 s)) = true := by decide
  simpa using List.all_eq_true.mp cert j (all_mem 3 j)

private theorem mass_shape {n} (ps : List (Entry n)) (distinct : (ps.map Prod.fst).Nodup)
    (signs : ∀ e ∈ ps, e.2 = 1 ∨ e.2 = -1) :
    (∀ t, signedOrZero (coeff ps t)) ∧ countMag n 1 (coeff ps) = ps.length := by
  induction ps with
  | nil => exact ⟨fun _ => Or.inl rfl, total_zero n⟩
  | cons e ps ih =>
    obtain ⟨p,s⟩ := e
    simp only [List.map_cons,List.nodup_cons] at distinct
    obtain ⟨values,mass⟩ := ih distinct.2 (fun z hz => signs z (by simp [hz]))
    have hs : s = 1 ∨ s = -1 := signs (p,s) (by simp)
    have absent := coeff_absent ps p distinct.1
    refine ⟨?_,?_⟩
    · intro t; by_cases h : t = p
      · subst t; simpa [coeff,absent,signedOrZero] using (Or.inr hs : s = 0 ∨ s = 1 ∨ s = -1)
      · simpa [coeff,h] using values t
    · have add (t) : atMag 1 (coeff ((p,s)::ps) t) = indicatorAt p t + atMag 1 (coeff ps t) := by
        by_cases h : t = p
        · subst t; rcases hs with hs|hs <;> simp [coeff,absent,indicatorAt,atMag,hs]
        · simp [coeff,h,indicatorAt]
      unfold countMag at mass ⊢
      rw [show (fun t => atMag 1 (coeff ((p,s)::ps) t)) = _ from funext add,total_add,indicator_total,mass]
      simp; omega

theorem cube14 : CubeWitness 14 (coeff entries) := by
  have shape := mass_shape entries (by decide) (by
    intro e he
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp he
    cases h : signBit 3 j <;> simp [sgn,h])
  refine ⟨?_,shape.1,shape.2.trans (by decide),?_⟩
  · intro x k constant
    have val (j : Slot 3) := constant (pack (freq 3 j)) (by
      rw [entry_value]; cases h : signBit 3 j <;> decide)
    have law (j : Slot 3) : sgn (dot 3 (freq 3 j) (unpack x)) = k := by
      rw [← char_pack,pack_unpack]; exact val j
    have base := law (baseSlot 3)
    rw [freq_base,dot_zero] at base
    have hz := detects 3 (unpack x) (fun j => by
      have h := law j
      cases v : dot 3 (freq 3 j) (unpack x) <;> simp [v,sgn] at h ⊢ <;> change (1 : Int) = k at base <;> omega)
    rw [← pack_unpack x,hz]; rfl
  · intro x
    have transform : walsh 14 (coeff entries) x = eval 3 (unpack x) := by
      rw [walsh_coeff]; unfold eval entries
      simp only [List.map_map,Function.comp_def]
      apply congrArg List.sum
      apply List.map_congr_left
      intro j _
      rw [← pack_unpack x,char_pack,sgn_xor,pack_unpack]
    rw [transform]
    rcases amplitude8 (unpack x) with h|h <;> rw [h] <;> decide

/-- The rank-14 endpoint has a 32-pair direction. This records the
rank hypothesis needed by the proposed six-pair bound. -/
theorem has_period_witness_14 :
    ∃ (f : Cube 14 → Int) (d : Cube 14), CubeWitness 14 f ∧ d ≠ origin 14 ∧
      pairSum 14 (fun t => atMag 1 (f t)) d = 32 := by
  let d := pack (freq 3 (false,true,baseSlot 2))
  let s := fun t => atMag 1 (coeff entries t)
  have nz : d ≠ origin 14 := by decide
  refine ⟨coeff entries,d,cube14,nz,?_⟩
  have shifted : (allSlots 3).all (fun j =>
      s (vxor 14 (pack (freq 3 j)) d) == 1) = true := by decide
  have stable (t : Cube 14) : s t * s (vxor 14 t d) = s t := by
    by_cases ht : t ∈ entries.map Prod.fst
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp ht
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp he
      have step : s (vxor 14 (pack (freq 3 j)) d) = 1 := by
        simpa using List.all_eq_true.mp shifted j hj
      rw [step,Int.mul_one]
    · have zero : s t = 0 := by simp [s,coeff_absent entries t ht,atMag]
      rw [zero,Int.zero_mul]
  have expand (n) (a b : Cube n → Int) (w : Cube n) :
      corr n a b w = total n (fun t => a t * b (vxor n t w)) := by
    induction n with
    | zero => cases w; rfl
    | succ n ih =>
      obtain ⟨c,w⟩ := w
      cases c <;> simp [corr,total,vxor,ih]
  have twice := corr_double 14 s d nz
  rw [expand,funext stable] at twice
  have cardinal : total 14 s = 64 := cube14.2.2.1
  change pairSum 14 s d = 32
  omega

end Walsh64.Endpoint

namespace Walsh64

theorem has_witness_14 : HasWitness 14 := ⟨_, Endpoint.cube14⟩

end Walsh64
