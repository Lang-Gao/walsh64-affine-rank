import Walsh64.FoldFrame

namespace Walsh64

private theorem two_doubles (n) (g : Cube n → Int) (num : countMag n 2 g = 2) :
    ∃ p q, p ≠ q ∧ ∀ t, doubled (g t) ↔ t = p ∨ t = q := by
  let test := fun t => decide (g t = 2 ∨ g t = -2)
  let xs := (cubeList n).filter test
  have len : xs.length = 2 := by
    have hc := count_flags_list n test
    change total n (fun t => if g t = 2 ∨ g t = -2 then 1 else 0) = 2 at num
    simp only [test,decide_eq_true_eq] at hc
    change ((cubeList n).filter test).length = 2
    rw [← List.countP_eq_length_filter]; dsimp [test]; omega
  have mem (t) : t ∈ xs ↔ doubled (g t) := by simp [xs,test,doubled,cube_mem]
  have nd : xs.Nodup := (cube_nodup n).filter _
  match xs, len, nd, mem with
  | p::q::[], _, hn, hm =>
    exact ⟨p,q,by simpa using hn,fun t => by simpa using (hm t).symm⟩
  | [], h, _, _ => contradiction
  | _::[], h, _, _ => simp at h
  | _::_::_::_, h, _, _ => simp only [List.length_cons] at h; omega

private theorem pos_injective {n d} (c : Axis n d) {u v} (he : c.pos u = c.pos v) : u = v := by
  have aux {α β : Type} (l : List α) (p : α → β) (nd : (l.map p).Nodup)
      (a b : α) (ha : a ∈ l) (hb : b ∈ l) (h : p a = p b) : a = b := by
    induction l with
    | nil => contradiction
    | cons x l ih =>
      have ⟨hx,ht⟩ := List.nodup_cons.mp nd
      by_cases ea : a = x
      · by_cases eb : b = x
        · exact ea.trans eb.symm
        · exact (hx (List.mem_map.mpr ⟨b,(List.mem_cons.mp hb).resolve_left eb,
              h.symm.trans (congrArg p ea)⟩)).elim
      · by_cases eb : b = x
        · exact (hx (List.mem_map.mpr ⟨a,(List.mem_cons.mp ha).resolve_left ea,
              h.trans (congrArg p eb)⟩)).elim
        · exact ih ht ((List.mem_cons.mp ha).resolve_left ea) ((List.mem_cons.mp hb).resolve_left eb)
  exact aux _ c.pos (c.perm.symm.nodup (cube_nodup _)) _ _ (cube_mem _ u) (cube_mem _ v) he

/-- The axis and the exceptional fiber are constructed from the two
coefficient locations; neither is supplied as a certificate. -/
theorem align_two (n) (g : Cube (n+1) → Int) (num : countMag (n+1) 2 g = 2) :
    ∃ (e : Cube (n+1)) (c : Axis n e) (w : Cube n),
      e ≠ origin (n+1) ∧ ∀ (b : Bool) (t : Cube n), doubled (g (c.pos (b,t))) ↔ t = w := by
  obtain ⟨p,q,pq,ds⟩ := two_doubles _ g num
  let e := vxor _ p q
  have hne : e ≠ origin (n+1) := fun h => pq ((xor_origin_iff _ p q).mp h)
  let c := chooseAxis n e hne
  obtain ⟨⟨b,w⟩,_,hp⟩ := List.mem_map.mp (c.perm.symm.mem_iff.mp (cube_mem _ p))
  refine ⟨e,c,w,hne,?_⟩
  have hq : c.pos (!b,w) = q := by
    have h := c.axis w
    change vxor _ _ _ = vxor _ p q at h
    cases b
    · rw [hp] at h
      have h' := congrArg (vxor _ p) h
      simpa only [xor_twice] using h'
    · rw [hp] at h
      have h' := congrArg (vxor _ p) h
      simpa only [xor_sandwich,xor_twice] using h'
  intro a t
  rw [ds,← hp,← hq]
  constructor
  · rintro (h|h) <;> exact congrArg Prod.snd (pos_injective c h)
  · rintro rfl
    cases a <;> cases b <;> simp

private theorem quad_only (u v : Int) (hu : signedOrZero u) (hv : signedOrZero v) (b : Bool) :
    atMag 4 (if b then u-v else u+v) = 0 := by
  rcases hu with h|h|h <;> rcases hv with k|k|k <;> cases b <;> simp [h,k,atMag]

private theorem quad_side (u v : Int) (hu : doubled u) (hv : doubled v) :
    ∃ b : Bool, atMag 4 (if b then u-v else u+v) = 1 ∧
      atMag 4 (if !b then u-v else u+v) = 0 := by
  rcases hu with h|h <;> rcases hv with k|k <;> subst u <;> subst v <;> decide

/-- Folding the sole aligned double fiber creates exactly one quadruple on
one side and none on the other. All other cofibers start with signed terms. -/
theorem select_active (n) (g : Cube (n+1) → Int) (w : Cube n)
    (val : ∀ t, signedOrZero (g t) ∨ doubled (g t))
    (atW : ∀ (b : Bool) (t : Cube n), doubled (g (b,t)) ↔ t = w) :
    (∀ t, (signedOrZero (g (false,t)) ∧ signedOrZero (g (true,t))) ∨
            (doubled (g (false,t)) ∧ doubled (g (true,t)))) ∧
    ∃ act, countMag n 4 (fold n g act) = 1 ∧ countMag n 4 (fold n g (!act)) = 0 := by
  have away (b : Bool) (t : Cube n) (ht : t ≠ w) : signedOrZero (g (b,t)) :=
    (val _).resolve_right fun h => ht ((atW b t).mp h)
  constructor
  · intro t
    by_cases ht : t = w
    · exact Or.inr ⟨(atW _ _).mpr ht,(atW _ _).mpr ht⟩
    · exact Or.inl ⟨away _ t ht,away _ t ht⟩
  obtain ⟨b,hb,hi⟩ := quad_side _ _ ((atW false w).mpr rfl) ((atW true w).mpr rfl)
  refine ⟨b,?_,?_⟩
  · rw [← indicator_total w]; apply congrArg (total n); funext t
    by_cases ht : t = w
    · subst t; simpa [indicatorAt,fold] using hb
    · simpa [indicatorAt,ht,fold] using quad_only _ _ (away false t ht) (away true t ht) b
  · rw [← total_zero n]; apply congrArg (total n); funext t
    by_cases ht : t = w
    · subst t; exact hi
    · exact quad_only _ _ (away false t ht) (away true t ht) (!b)

end Walsh64
