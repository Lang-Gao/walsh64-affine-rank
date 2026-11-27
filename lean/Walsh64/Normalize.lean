import Walsh64.UpperBound
import Walsh64.Axes

namespace Walsh64

private theorem cube_length (n) : (cubeList n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [cubeList, ih, Nat.pow_succ]; omega

private theorem node_nodup {α β : Type} (l : List α) (fn : α → β)
    (hi : ∀ x y, fn x = fn y → x = y) (hd : l.Nodup) : (l.map fn).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp hd
    apply List.nodup_cons.mpr
    refine ⟨?_,ih hl⟩
    intro hm
    obtain ⟨v,hv,he⟩ := List.mem_map.mp hm
    exact ha (hi _ _ he ▸ hv)

theorem cube_nodup (n) : (cubeList n).Nodup := by
  induction n with
  | zero => simp [cubeList]
  | succ n ih =>
    have nodup (b : Bool) := node_nodup (cubeList n) (fun t => (b,t))
      (fun _ _ h => congrArg Prod.snd h) ih
    apply List.pairwise_append.mpr
    refine ⟨nodup false, nodup true, ?_⟩
    intro x hx y hy he
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
    exact Bool.noConfusion (congrArg Prod.fst he)

private def active (n) (f : Cube n → Int) :=
  (cubeList n).filter (fun t => f t != 0)

private theorem active_mem (n) (f : Cube n → Int) (v : Cube n) :
    v ∈ active n f ↔ f v ≠ 0 := by simp [active,cube_mem]

private theorem active_count (n) (f : Cube n → Int) (hs : ∀ t, signedOrZero (f t)) :
    ((active n f).length : Int) = countMag n 1 f := by
  induction n with
  | zero =>
    rcases hs () with h|h|h <;> simp [active, cubeList, countMag, total, atMag, h]
  | succ n ih =>
    have l := ih (fun t => f (false,t)) (fun t => hs (false,t))
    have r := ih (fun t => f (true,t)) (fun t => hs (true,t))
    simp only [active, ← List.countP_eq_length_filter] at l r ⊢
    simp only [cubeList, List.countP_append, List.countP_map, Function.comp_def,
      Int.natCast_add, countMag, total] at l r ⊢
    omega

private def allDifferences (n) (ps : List (Cube n)) :=
  ps.flatMap (fun p => ps.map (vxor n p))

private theorem diffs_length (n) (ps : List (Cube n)) :
    (allDifferences n ps).length = ps.length * ps.length := by
  have h (xs : List (Cube n)) :
      (xs.flatMap (fun p => ps.map (vxor n p))).length = xs.length * ps.length := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_cons,ih,Nat.succ_mul]
      omega
  exact h ps

private theorem choose_missing (n) (hn : 15 ≤ n) (ps : List (Cube (n+1))) (sz : ps.length = 64) :
    ∃ d, d ≠ origin (n+1) ∧ d ∉ allDifferences (n+1) ps := by
  apply Classical.byContradiction
  intro no
  have sub (x) (_ : x ∈ cubeList (n+1)) : x ∈ origin (n+1) :: allDifferences (n+1) ps := by
    by_cases h : x = origin (n+1)
    · simp [h]
    · by_cases h' : x ∈ allDifferences (n+1) ps
      · simp [h']
      · exact (no ⟨x,h,h'⟩).elim
  have h := length_bound _ _ (cube_nodup _) sub
  rw [cube_length, List.length_cons, diffs_length, sz] at h
  have hp : 2^16 ≤ 2^(n+1) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem projection_step : ProjectionStep := by
  intro n hn hw
  obtain ⟨f,span,signed,size,flat⟩ := hw
  have hsize := active_count (n+1) f signed
  rw [size] at hsize
  obtain ⟨d,hd,miss⟩ := choose_missing n hn (active (n+1) f) (by omega)
  let c := chooseAxis n d hd
  let g : Cube (n+1) → Int := fun t => f (c.pos t)
  have signed' (t) : signedOrZero (g t) := signed _
  have flat' (x) : walsh (n+1) g x * walsh (n+1) g x = 64 := by
    have h := walsh_reindex _ c.coordinates f x
    change walsh (n+1) g x = 1 * walsh (n+1) f (c.dual x) at h
    simpa only [h, Int.one_mul] using flat (c.dual x)
  have span' : FullAffine (n+1) g := by
    intro x k h
    apply c.detects
    apply span (c.dual x) k
    intro t ht
    have hm := c.perm.symm.mem_iff.mp (cube_mem (n+1) t)
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hm
    have hl := c.coordinates.law v x
    change character (n+1) v x = 1 * character (n+1) (c.pos v) (c.dual x) at hl
    rw [Int.one_mul] at hl
    exact hl.symm.trans (h v ht)
  have noPairs (t) : g (false,t) = 0 ∨ g (true,t) = 0 := by
    by_cases h : g (false,t) = 0
    · exact Or.inl h
    · right
      apply Classical.byContradiction
      intro h'
      apply miss
      rw [← c.axis t]
      apply List.mem_flatMap.mpr
      exact ⟨_, (active_mem _ f _).mpr h, List.mem_map.mpr ⟨_, (active_mem _ f _).mpr h', rfl⟩⟩
  exact ⟨fold n g false, collision_free_projection n g span' signed' flat' noPairs⟩

/-- The main upper bound now has precisely the two outstanding interfaces:
the rank-15 geometric reduction and finite catalogue coverage. -/
theorem upper_bound_of_geometry_and_catalogue (g : GeometricReduction) (c : CatalogueCoverage) :
    UpperBound := upper_bound_of_obligations projection_step g c

end Walsh64
