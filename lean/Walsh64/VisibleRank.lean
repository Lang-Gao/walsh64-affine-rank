import Walsh64.PlaneRank

namespace Walsh64.VisibleRank

open PlaneRank

/-- A list has at least as many entries as the dimension of its span. -/
theorem rank_le_length {k} (xs : List (Cube k)) : rank xs ≤ xs.length := by
  classical
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons p ps ih => rw [rank_cons,List.length_cons]; split <;> omega

/-- Independent frequencies admit any prescribed pattern of signs. -/
theorem interpolate {α : Type} {k} (xs : List α) (site : α → Cube k) (wanted : α → Int)
    (ind : rank (xs.map site) = xs.length) (signs : ∀ i, wanted i = 1 ∨ wanted i = -1) :
    ∃ y, ∀ i ∈ xs, character k (site i) y = wanted i := by
  classical
  induction xs with
  | nil => exact ⟨origin k,by simp⟩
  | cons i xs ih =>
    rw [List.map_cons,rank_cons,List.length_cons] at ind
    have small := rank_le_length (xs.map site)
    simp only [List.length_map] at small
    have hi : ¬ InSpan (xs.map site) (site i) := by
      intro h; rw [if_pos h] at ind; omega
    rw [if_neg hi] at ind
    obtain ⟨y,hy⟩ := ih (by omega)
    by_cases ok : character k (site i) y = wanted i
    · exact ⟨y,fun j hj => (List.mem_cons.mp hj).elim (fun e => e ▸ ok) (hy j)⟩
    · obtain ⟨u,hu,off⟩ := separating (xs.map site) (site i) hi
      refine ⟨vxor k y u,?_⟩
      intro j hj; rw [character_xor]
      rcases List.mem_cons.mp hj with rfl|hj
      · have a := character_sign k (site j) y; have b := signs j
        rw [off]; omega
      · rw [hy j hj,hu _ (List.mem_map.mpr ⟨j,hj,rfl⟩),Int.mul_one]

private theorem full_nodup {α : Type} {k} (xs : List α) (site : α → Cube k)
    (full : rank (xs.map site) = xs.length) : xs.Nodup := by
  classical
  induction xs with
  | nil => exact .nil
  | cons i xs ih =>
    rw [List.map_cons,rank_cons,List.length_cons] at full
    have le := rank_le_length (xs.map site)
    simp only [List.length_map] at le
    by_cases h : InSpan (xs.map site) (site i)
    · rw [if_pos h] at full; omega
    · rw [if_neg h] at full
      exact List.nodup_cons.mpr ⟨fun e => h (.point (List.mem_map.mpr ⟨i,e,rfl⟩)), ih (by omega)⟩

private theorem sum_congr {α : Type} (xs : List α) {f g : α → Int}
    (eq : ∀ i ∈ xs, f i = g i) : (xs.map f).sum = (xs.map g).sum :=
  congrArg List.sum (List.map_congr_left eq)

private theorem isolate {α : Type} [DecidableEq α] (xs : List α) (v : α → Int) (i : α)
    (nd : xs.Nodup) (mem : i ∈ xs) :
    (xs.map (fun j => v j * (if j=i then -1 else 1))).sum = (xs.map v).sum - 2*v i := by
  induction xs with
  | nil => contradiction
  | cons j xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    by_cases e : j=i
    · subst j
      have eq : (xs.map (fun j => v j * (if j=i then -1 else 1))).sum = (xs.map v).sum :=
        sum_congr _ (fun j h => by have ne : j≠i := fun same => fresh (same ▸ h); simp [ne])
      simp [eq]; omega
    · have later := (List.mem_cons.mp mem).resolve_left (Ne.symm e)
      simp [e,ih tail later]; omega

private theorem sum_const {α : Type} (xs : List α) (k : Int) :
    (xs.map (fun _ => k)).sum = xs.length*k := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih,Int.add_mul,Int.add_comm]

/-- If an endpoint is separated from the other labels, flipping only that
coefficient changes a flat value by eight when the pair is active. -/
private theorem first_dependent {α Y : Type} {k} (p : α) (xs : List α) (site : α → Cube k)
    (base : Y → Int) (v : Y → α → Int)
    (vals : ∀ a, v a p = 0 ∨ v a p = 1 ∨ v a p = -1)
    (visible : ∃ a, v a p ≠ 0)
    (flat : ∀ a x, let z := base a + 4*(((p::xs).map (fun i => v a i * character k (site i) x)).sum)
                   z=8 ∨ z= -8) :
    InSpan (xs.map site) (site p) := by
  apply Classical.byContradiction; intro absent
  obtain ⟨x,on,off⟩ := separating _ _ absent
  obtain ⟨a,hit⟩ := visible
  have same := sum_congr xs (f:=fun i => v a i * character k (site i) x) (g:=v a)
    (fun i hi => by dsimp only; rw [on _ (List.mem_map.mpr ⟨i,hi,rfl⟩),Int.mul_one])
  have z := flat a (origin k); have next := flat a x; have sig := vals a
  simp only [List.map_cons,List.sum_cons,char_at_origin,Int.mul_one] at z
  simp only [List.map_cons,List.sum_cons,off,same,Int.mul_neg_one] at next
  change base a + 4*(v a p + (xs.map (v a)).sum) = 8 ∨
    base a + 4*(v a p + (xs.map (v a)).sum) = -8 at z
  omega

/-- For a list of visible pairs whose contributions have magnitude zero
or four, at least two list positions are redundant when the projected
rank is four or higher. Repeated projected labels are allowed. -/
theorem visible_rank {α Y : Type} {k} (ls : List α) (site : α → Cube k) (base : Y → Int)
    (v : Y → α → Int)
    (vals : ∀ a i, i ∈ ls → v a i = 0 ∨ v a i = 1 ∨ v a i = -1)
    (visible : ∀ i, i ∈ ls → ∃ a, v a i ≠ 0)
    (flat : ∀ a x, let z := base a + 4*((ls.map (fun i => v a i * character k (site i) x)).sum)
                   z=8 ∨ z= -8) :
    rank (ls.map site) ≤ 3 ∨ rank (ls.map site) + 2 ≤ ls.length := by
  classical
  cases ls with
  | nil => exact .inl (by change 0 ≤ 3; decide)
  | cons p xs =>
    have dep := first_dependent p xs site base v (fun a => vals a p (.head _)) (visible p (.head _)) flat
    rw [List.map_cons,rank_cons,if_pos dep,Nat.add_zero,List.length_cons]
    by_cases small : rank (xs.map site) ≤ 3
    · exact .inl small
    right; apply Classical.byContradiction; intro bad
    have le := rank_le_length (xs.map site); simp only [List.length_map] at le
    have full : rank (xs.map site) = xs.length := by omega
    have nd := full_nodup xs site full
    have atZero (a : Y) : base a + 4*(v a p + (xs.map (v a)).sum) = 8 ∨
        base a + 4*(v a p + (xs.map (v a)).sum) = -8 := by simpa [char_at_origin] using flat a (origin k)
    have sync (a : Y) (i : α) (hi : i ∈ xs) : v a i = 0 ↔ v a p = 0 := by
      let t := fun j : α => if j=i then (-1:Int) else 1
      obtain ⟨x,hx⟩ := interpolate xs site t full (fun _ => by unfold t; split <;> simp)
      have atX (a : Y) :
          base a + 4*(v a p * character k (site p) x + ((xs.map (v a)).sum - 2*v a i)) = 8 ∨
          base a + 4*(v a p * character k (site p) x + ((xs.map (v a)).sum - 2*v a i)) = -8 := by
        have eq := sum_congr xs (f:=fun j => v a j * character k (site j) x) (g:=fun j => v a j * t j)
          (fun j hj => by dsimp only; rw [hx j hj])
        simpa [eq,t,isolate xs (v a) i nd hi] using flat a x
      have flips : character k (site p) x = -1 := by
        rcases character_sign k (site p) x with hp|hp
        · obtain ⟨b,hb⟩ := visible i (.tail _ hi)
          have z := atZero b; have h := atX b; rw [hp,Int.mul_one] at h
          have s := vals b i (.tail _ hi); omega
        · exact hp
      have z := atZero a; have h := atX a; rw [flips,Int.mul_neg_one] at h
      have si := vals a i (.tail _ hi); have sp := vals a p (.head _); omega
    obtain ⟨a,hit⟩ := visible p (.head _)
    have active (i) (hi : i ∈ xs) : v a i = 1 ∨ v a i = -1 :=
      (vals a i (.tail _ hi)).resolve_left (fun e => hit ((sync a i hi).mp e))
    let want := fun i : α => if v a i = -1 then (-1:Int) else 1
    have signs (i) : want i = 1 ∨ want i = -1 := by unfold want; split <;> simp
    obtain ⟨x,hx⟩ := interpolate xs site want full signs
    obtain ⟨y,hy⟩ := interpolate xs site (fun i => -want i) full (fun i => by
      dsimp only; rcases signs i with s|s <;> rw [s] <;> decide)
    have plus := sum_congr xs (f:=fun i => v a i * character k (site i) x) (g:=fun _ => 1)
      (fun i hi => by dsimp only; rw [hx i hi]; rcases active i hi with h|h <;> simp [want,h])
    have minus := sum_congr xs (f:=fun i => v a i * character k (site i) y) (g:=fun _ => -1)
      (fun i hi => by dsimp only; rw [hy i hi]; rcases active i hi with h|h <;> simp [want,h])
    have fx := flat a x; have fy := flat a y
    simp only [List.map_cons,List.sum_cons,plus,minus,sum_const,Int.mul_one,Int.mul_neg_one] at fx fy
    rcases vals a p (.head _) with h|h|h <;> rcases character_sign k (site p) x with l|l <;>
      rcases character_sign k (site p) y with r|r <;> rw [l,h] at fx <;> rw [r,h] at fy <;> omega

end Walsh64.VisibleRank
