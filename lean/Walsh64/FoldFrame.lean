import Walsh64.Remaining

namespace Walsh64

theorem total_list (n) (f : Cube n → Int) : total n f = ((cubeList n).map f).sum := by
  induction n with
  | zero => simp [cubeList,total]
  | succ n ih => simp only [cubeList,total,List.map_append,List.map_map,Function.comp_def,sum_append,ih]

theorem frame_total {n d} (c : Axis n d) (f : Cube (n+1) → Int) :
    total (n+1) (fun t => f (c.pos t)) = total (n+1) f := by
  rw [total_list,total_list]
  simpa only [List.map_map,Function.comp_def] using perm_sum (c.perm.map f)

theorem frame_walsh {n d} (c : Axis n d) (f : Cube (n+1) → Int) (x) :
    walsh (n+1) (fun t => f (c.pos t)) x = walsh (n+1) f (c.dual x) := by
  have h := walsh_reindex _ c.coordinates f x
  simpa only [Axis.coordinates,Int.one_mul] using h

theorem frame_full {n d} (c : Axis n d) (f : Cube (n+1) → Int) (h : FullAffine (n+1) f) :
    FullAffine (n+1) (fun t => f (c.pos t)) := by
  intro x k hk
  apply c.detects
  apply h (c.dual x) k
  intro z hz
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp (c.perm.symm.mem_iff.mp (cube_mem _ z))
  have law := c.coordinates.law v x
  simp only [Axis.coordinates,Int.one_mul] at law
  exact law.symm.trans (hk v hz)

theorem frame_witness {n d} (c : Axis n d) (f : Cube (n+1) → Int) (h : CubeWitness (n+1) f) :
    CubeWitness (n+1) (fun t => f (c.pos t)) :=
  ⟨frame_full c f h.1,fun t => h.2.1 _, (frame_total c (fun t => atMag 1 (f t))).trans h.2.2.1,
    fun x => by rw [frame_walsh]; exact h.2.2.2 _⟩

private theorem xor_zero_left (n) (v : Cube n) : vxor n (origin n) v = v := by
  induction n with
  | zero => cases v; rfl
  | succ n ih => obtain ⟨b,v⟩ := v; simp [vxor,origin,ih]

theorem frame_zero_iff {n d} (c : Axis n d) (t) : c.pos t = origin (n+1) ↔ t = origin (n+1) := by
  have he := walsh_injective (n+1) (fun t => spike (n+1) 1 (c.pos t)) (spike (n+1) 1)
    (fun x => by rw [frame_walsh,walsh_spike,walsh_spike]) t
  constructor
  · intro h; by_cases h' : t = origin (n+1)
    · exact h'
    · rw [h,spike_origin,spike_off _ _ _ h'] at he; contradiction
  · intro h; by_cases h' : c.pos t = origin (n+1)
    · exact h'
    · rw [spike_off _ _ _ h',h,spike_origin] at he; contradiction

def headDir (n : Nat) : Cube (n+1) := (true,origin n)

theorem head_nonzero (n) : headDir n ≠ origin (n+1) :=
  fun he => Bool.noConfusion (congrArg Prod.fst he)

theorem frame_head {n d} (c : Axis n d) : c.pos (headDir n) = d := by
  have h := c.axis (origin n)
  change vxor (n+1) (c.pos (origin (n+1))) (c.pos (headDir n)) = d at h
  rwa [(frame_zero_iff c _).mpr rfl,xor_zero_left] at h

/-- Correlation is equivariant by the Walsh product identity and
injectivity. This establishes the change of coordinates for pair counts. -/
theorem frame_pairs {n d} (c : Axis n d) (f : Cube (n+1) → Int) (v) (hv : v ≠ origin (n+1)) :
    pairSum (n+1) (fun t => f (c.pos t)) v = pairSum (n+1) f (c.pos v) := by
  have cc := walsh_injective (n+1) (corr _ (fun t => f (c.pos t)) (fun t => f (c.pos t)))
    (fun t => corr _ f f (c.pos t)) (fun x => by rw [walsh_corr,frame_walsh,frame_walsh,walsh_corr]) v
  have hn : c.pos v ≠ origin (n+1) := fun h => hv ((frame_zero_iff c v).mp h)
  rw [corr_double _ _ v hv,corr_double _ _ _ hn] at cc
  omega

theorem corr_product (n) (f g : Cube n → Int) :
    corr n f g (origin n) = total n (fun t => f t * g t) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [origin,corr,total,Bool.not_false,ih]

theorem head_pairs {n} (s : Cube (n+1) → Int) :
    pairSum (n+1) s (headDir n) = total n (fun t => s (false,t) * s (true,t)) :=
  corr_product _ _ _

/-- Both lifts, counted together, count each pair in the quotient with
weight equal to the product of its two original fiber sizes. -/
theorem lift_sum (n) (u : Cube (n+1) → Int) (e : Cube n) (he : e ≠ origin n) :
    pairSum (n+1) u (false,e) + pairSum (n+1) u (true,e) =
      pairSum n (fun t => u (false,t) + u (true,t)) e := by
  let l := fun t => u (false,t)
  let r := fun t => u (true,t)
  have hl := corr_double n l e he
  have hr := corr_double n r e he
  have ht := corr_double n (fun t => l t + r t) e he
  rw [corr_add_left,corr_symm n l,corr_symm n r,corr_add_left,corr_add_left,corr_symm n r l] at ht
  change (pairSum n l e + pairSum n r e) + corr n l r e = pairSum n (fun t => l t + r t) e
  omega

theorem count_nonneg (n) (a : Int) (f : Cube n → Int) : 0 ≤ countMag n a f := by
  rw [← total_zero n]; apply total_mono
  intro t; unfold atMag; split <;> decide

theorem count_flags_list (n) (p : Cube n → Bool) :
    total n (fun t => if p t then 1 else 0) = ((cubeList n).countP p : Int) := by
  induction n with
  | zero => cases h : p () <;> simp [cubeList,total,h]
  | succ n ih => simp only [cubeList,total,List.countP_append,List.countP_map,Function.comp_def,Int.natCast_add,ih]

def indicatorAt {n} (v : Cube n) (t : Cube n) : Int := if t = v then 1 else 0

theorem indicator_total {n} (v : Cube n) : total n (indicatorAt v) = 1 := by
  have h := count_flags_list n (fun t => decide (t = v))
  simp only [decide_eq_true_eq] at h
  rw [show indicatorAt v = (fun t => if t = v then 1 else 0) from rfl,h]
  have aux {α : Type} [DecidableEq α] (l : List α) (a : α) (hn : l.Nodup) (ha : a ∈ l) :
      l.countP (fun t => decide (t = a)) = 1 := by
    induction l with
    | nil => contradiction
    | cons b l ih =>
      obtain ⟨hb,hn⟩ := List.nodup_cons.mp hn
      by_cases e : b = a
      · subst b
        have z : l.countP (fun t => decide (t = a)) = 0 := by
          by_cases hh : 0 < l.countP (fun t => decide (t = a))
          · obtain ⟨x,hx,he⟩ := List.countP_pos_iff.mp hh
            exact (hb (of_decide_eq_true he ▸ hx)).elim
          · omega
        simp [List.countP_cons,z]
      · have ha' : a ∈ l := (List.mem_cons.mp ha).resolve_left (Ne.symm e)
        simp [List.countP_cons,e,ih hn ha']
  rw [aux _ _ (cube_nodup n) (cube_mem n v)]; rfl

end Walsh64
