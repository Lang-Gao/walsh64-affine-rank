import Walsh64.Normalize
import Walsh64.Multiplicity

namespace Walsh64

private def flag (b : Bool) : Int := if b then 1 else 0

private theorem corr_flags (n) (p q : Cube n → Bool) (d : Cube n) :
    corr n (fun x => flag (p x)) (fun x => flag (q x)) d =
      ((cubeList n).countP (fun x => q (vxor n x d) && p x) : Int) := by
  induction n with
  | zero => cases d; cases hp : p () <;> cases hq : q () <;> simp [cubeList,corr,vxor,flag,hp,hq]
  | succ n ih =>
    obtain ⟨b,d⟩ := d
    cases b <;> simp only [corr, cubeList, List.countP_append, List.countP_map,
      Function.comp_def, Int.natCast_add, vxor, Bool.not_true, Bool.not_false,
      Bool.false_xor, Bool.true_xor, ih]

private theorem signed_counts (n) (f : Cube n → Int) (hs : ∀ t, signedOrZero (f t)) :
    let p := (cubeList n).countP (fun t => f t == 1)
    let m := (cubeList n).countP (fun t => f t == -1)
    (p : Int) + m = countMag n 1 f ∧ (p : Int) - m = walsh n f (origin n) := by
  induction n with
  | zero =>
    rcases hs () with h|h|h <;> simp [h,cubeList,countMag,total,atMag,walsh,origin]
  | succ n ih =>
    have l := ih (fun t => f (false,t)) (fun t => hs (false,t))
    have r := ih (fun t => f (true,t)) (fun t => hs (true,t))
    simp only [cubeList, List.countP_append, List.countP_map, Function.comp_def,
      Int.natCast_add, countMag, total, walsh, origin, Bool.false_eq_true, ↓reduceIte] at l r ⊢
    omega

theorem signs_of_square (x : Int) (h : x*x = 64) : x = 8 ∨ x = -8 := by
  have h' : (x-8)*(x+8) = 0 := by
    simp only [Int.sub_mul, Int.mul_add, h]; omega
  rcases Int.mul_eq_zero.mp h' with h'|h' <;> omega

/-- Section 2 in terms of the original signed coefficient array. The
point multiplicity cap is the sole additional hypothesis. -/
theorem exists_four (n) (f : Cube n → Int) (hw : CubeWitness n f)
    (bound : ∀ d, d ≠ origin n → pairSum n (fun t => atMag 1 (f t)) d ≤ 6) :
    ∃ d, d ≠ origin n ∧ pairSum n (fun t => atMag 1 (f t)) d = 4 := by
  obtain ⟨_,hs,size,flat⟩ := hw
  let p := fun t => f t == 1
  let q := fun t => f t == -1
  let ps := (cubeList n).filter p
  have counts := signed_counts n f hs
  have fo := signs_of_square _ (flat (origin n))
  have sz : ps.length = 28 ∨ ps.length = 36 := by
    change ((cubeList n).filter (fun t => f t == 1)).length = 28 ∨ _ = 36
    change ((cubeList n).filter (fun t => f t == 1)).length = 28 ∨
      ((cubeList n).filter (fun t => f t == 1)).length = 36
    rw [← List.countP_eq_length_filter]; dsimp only at counts; omega
  obtain ⟨s,hsp⟩ : ∃ s, s ∈ ps := List.length_pos_iff_exists_mem.mp (by omega)
  have hs1 : f s = 1 := by simpa [ps,p] using (List.mem_filter.mp hsp).2
  let xs := ps.erase s
  have hn : ps.Nodup := (cube_nodup n).filter p
  have memx (v) (hv : v ∈ xs) : v ≠ s ∧ f v = 1 := by
    obtain ⟨hne,hm⟩ := hn.mem_erase_iff.mp hv
    exact ⟨hne, by simpa [p] using (List.mem_filter.mp hm).2⟩
  have hxlen : xs.length % 2 = 1 := by
    change (ps.erase s).length % 2 = 1
    rw [List.length_erase_of_mem hsp]; omega
  let adj := fun v u => q (vxor n u (vxor n s v))
  let d := fun v => vxor n s v
  let unsigned := fun t => atMag 1 (f t)
  let mult := fun v => (pairSum n unsigned (d v)).toNat
  have hsigned : (fun t => flag (p t) - flag (q t)) = f := by
    funext t; rcases hs t with h|h|h <;> simp [p,q,flag,h]
  have hunsigned : (fun t => flag (p t) + flag (q t)) = unsigned := by
    funext t; rcases hs t with h|h|h <;> simp [p,q,flag,unsigned,atMag,h]
  have nonzero (v) (hv : v ∈ xs) : d v ≠ origin n :=
    fun he => (memx v hv).1 ((xor_origin_iff n s v).mp he).symm
  have rowInt (v) (hv : v ∈ xs) :
      pairSum n unsigned (d v) = 2 * (xs.countP (adj v) : Int) := by
    have hh := half_pairs n (fun t => flag (p t)) (fun t => flag (q t)) 64
      (by rw [hsigned]; exact flat) (d v) (nonzero v hv)
    rw [hunsigned, corr_flags] at hh
    have hps : ps.countP (adj v) =
        (cubeList n).countP (fun z => q (vxor n z (d v)) && p z) := List.countP_filter
    have hr := (List.perm_cons_erase hsp).countP_eq (p := adj v)
    have hz : adj v s = false := by simp [adj, q, xor_twice, (memx v hv).2]
    rw [List.countP_cons,hz] at hr
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hr
    change pairSum n unsigned (d v) = 2 * ((ps.erase s).countP (adj v) : Int)
    omega
  have hflag : (fun t => flag (f t != 0)) = unsigned := by
    funext t; rcases hs t with h|h|h <;> simp [unsigned,h,flag,atMag]
  have positive (v) (hv : v ∈ xs) : 0 < pairSum n unsigned (d v) := by
    have hh := corr_flags n (fun t => f t != 0) (fun t => f t != 0) (d v)
    rw [hflag,corr_double n unsigned (d v) (nonzero v hv)] at hh
    have hp : 0 < (cubeList n).countP (fun x => (f (vxor n x (d v)) != 0) && (f x != 0)) :=
      List.countP_pos_iff.mpr ⟨s,cube_mem n s,by simp [d,xor_twice,hs1,(memx v hv).2]⟩
    omega
  obtain ⟨v,hv,he⟩ := four_from_incidence xs adj mult hxlen
    (fun a b => congrArg q (xor_rotate n b s a))
    (fun a => by simp [adj, q, xor_sandwich, hs1])
    (fun v hv => by have h := rowInt v hv; unfold mult; omega)
    (fun v hv => by have h := bound (d v) (nonzero v hv); have h' := positive v hv
                    change 0 < (pairSum n unsigned (d v)).toNat ∧ (pairSum n unsigned (d v)).toNat ≤ 6
                    change pairSum n unsigned (d v) ≤ 6 at h; omega)
  refine ⟨d v, nonzero v hv, ?_⟩
  change (pairSum n unsigned (d v)).toNat = 4 at he
  change pairSum n unsigned (d v) = 4
  omega

end Walsh64
