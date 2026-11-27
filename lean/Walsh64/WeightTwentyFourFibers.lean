import Walsh64.CapTwentyFour
import Walsh64.SpanQuotient

namespace Walsh64.WeightTwentyFourFibers

open CapHigh PlaneRank

private theorem comm (n) (a b : Cube n) : vxor n a b = vxor n b a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a,x⟩ := a; obtain ⟨b,y⟩ := b; simp [vxor,Bool.xor_comm,ih x y]

private theorem assoc (n) (a b c : Cube n) :
    vxor n (vxor n a b) c = vxor n a (vxor n b c) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a,x⟩ := a; obtain ⟨b,y⟩ := b; obtain ⟨c,z⟩ := c
    simp [vxor,Bool.xor_assoc,ih x y z]

private theorem char_add (n) (p q y : Cube n) :
    character n (vxor n p q) y = character n p y * character n q y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a,p⟩ := p; obtain ⟨b,q⟩ := q; obtain ⟨e,y⟩ := y
    cases a <;> cases b <;> cases e <;> simp [vxor,character,ih,Int.mul_neg,Int.neg_mul]

private theorem filtered_count {n} (g : Cube n → Int) (test : Cube n → Bool) :
    total n (fun t => if test t then g t%2 else 0) = (((foldOddSupport g).filter test).length : Int) := by
  let both := fun t => test t && decide (g t % 2 = 1)
  have flags := count_flags_list n both
  have eq (t) : (if both t then (1:Int) else 0) = if test t then g t % 2 else 0 := by
    cases h : test t <;> by_cases k : g t%2=1 <;> simp [both,h,k] <;> omega
  rw [funext eq] at flags
  simpa only [foldOddSupport,List.filter_filter,List.countP_eq_length_filter,both] using flags

private theorem count_odd {n} (g : Cube n → Int) : ((foldOddSupport g).length : Int) = oddWeight g := by
  have same (xs : List (Cube n)) : xs.filter (fun _ => true) = xs := by
    induction xs with
    | nil => rfl
    | cons q qs ih => simp [ih]
  simpa [oddWeight,same] using (filtered_count g (fun _ => true)).symm

private theorem representatives {α β : Type} [DecidableEq β] (tag : α → β) (xs : List α)
    (size : ∀ t ∈ xs, 4 ≤ (xs.filter (fun x => decide (tag x=tag t))).length) :
    ∃ reps : List α, 4*reps.length ≤ xs.length ∧
      (∀ q ∈ reps, q ∈ xs) ∧ ∀ t ∈ xs, ∃ q ∈ reps, tag q=tag t := by
  induction len : xs.length using Nat.strongRecOn generalizing xs with
  | ind n ih =>
    cases xs with
    | nil => exact ⟨[],by simp,by simp,by simp⟩
    | cons a xs =>
      let hit := fun t => decide (tag t = tag a)
      let rest := (a::xs).filter (fun t => !hit t)
      have card := (List.filter_append_perm hit (a::xs)).length_eq
      simp only [List.length_append] at card
      change ((a::xs).filter hit).length + rest.length = (a::xs).length at card
      have four := size a (by simp); change 4 ≤ ((a::xs).filter hit).length at four
      have uniform (t) (ht : t ∈ rest) : 4 ≤ (rest.filter (fun x => decide (tag x=tag t))).length := by
        have mem := List.mem_filter.mp ht
        have miss : tag t ≠ tag a := by simpa [hit] using mem.2
        have eq : rest.filter (fun x => decide (tag x=tag t)) =
            (a::xs).filter (fun x => decide (tag x=tag t)) := by
          unfold rest; rw [List.filter_filter]; apply List.filter_congr; intro z _
          by_cases same : tag z = tag t
          · simp [hit,same,miss]
          · simp [same]
        rw [eq]; exact size t mem.1
      obtain ⟨rep,bound,sub,cover⟩ := ih rest.length (by omega) rest uniform rfl
      refine ⟨a::rep,by simp only [List.length_cons]; omega,?_,?_⟩
      · intro q hit'
        rcases List.mem_cons.mp hit' with eq|mem
        · exact eq ▸ List.mem_cons_self
        · exact (List.mem_filter.mp (sub _ mem)).1
      · intro t ht; by_cases same : tag t = tag a
        · exact ⟨a,by simp,same.symm⟩
        · obtain ⟨q,hq,e⟩ := cover t (List.mem_filter.mpr ⟨ht,by simp [hit,same]⟩)
          exact ⟨q,List.mem_cons_of_mem _ hq,e⟩

private theorem rank_append {n} (xs U : List (Cube n)) : rank (xs++U) ≤ xs.length + rank U := by
  classical
  induction xs with
  | nil => simp
  | cons q xs ih => rw [List.cons_append,rank_cons,List.length_cons]; split <;> omega

/-- A 24-point 16-divisible odd support with an eight-point hyperplane
section and zero-or-four translated overlaps has homogeneous rank at most
seven. The ranks and counts concern the actual support in its given cube. -/
theorem rank_of_coset_counts {n} (g : Cube n → Int) (div : Divisible 16 g)
    (u : Cube n) (k : Int) (hk : k=1 ∨ k= -1)
    (small : oddWeight (slice n g u k)=8) (big : oddWeight (slice n g u (-k))=16)
    (counts : ∀ w : Cube n, let j := total n (fun t =>
      slice n g u k (vxor n w t)%2 * (slice n g u (-k) t%2)); j=0 ∨ j=4) :
    hRank (foldOddSupport g) ≤ 7 := by
  let A := slice n g u k
  let B := slice n g u (-k)
  obtain ⟨p,U,rU,flat⟩ := CapTwentyFour.minimum_flat 3 A (slice_half 8 g div u k hk) small
  let tag := SpanQuotient.proj U
  have same (t q : Cube n) : tag t=tag q ↔ InSpan U (vxor n t q) := by
    rw [←SpanQuotient.kernel,SpanQuotient.linear,xor_origin_iff]
  have translated (q t : Cube n) : A (vxor n (vxor n p q) t) % 2=1 ↔ tag t=tag q := by
    rw [flat,assoc,xor_twice,comm n q t,same]
  let bs := foldOddSupport B
  have card : bs.length = 16 := by have z := (count_odd B).trans big; exact_mod_cast z
  have fiber (q) (hq : q ∈ bs) : (bs.filter (fun t => decide (tag t=tag q))).length=4 := by
    have eq (t) : A (vxor n (vxor n p q) t)%2 * (B t%2) =
        (if decide (tag t=tag q) then B t%2 else 0) := by
      by_cases e : tag t=tag q
      · simp [e,(translated q t).mpr e]
      · have no : A (vxor n (vxor n p q) t)%2 ≠ 1 := fun h => e ((translated q t).mp h)
        have z : A (vxor n (vxor n p q) t)%2 = 0 := by omega
        simp [e,z]
    have cut := counts (vxor n p q)
    change total n (fun t => A (vxor n (vxor n p q) t)%2 * (B t%2)) = 0 ∨
      total n (fun t => A (vxor n (vxor n p q) t)%2 * (B t%2)) = 4 at cut
    rw [funext eq,filtered_count] at cut
    have mem : q ∈ bs.filter (fun t => decide (tag t=tag q)) := List.mem_filter.mpr ⟨hq,by simp⟩
    have pos := List.length_pos_of_mem mem
    change ((bs.filter (fun t => decide (tag t=tag q))).length : Int)=0 ∨
      ((bs.filter (fun t => decide (tag t=tag q))).length : Int)=4 at cut
    omega
  obtain ⟨reps,num,sub,cover⟩ := representatives tag bs (fun q hq => Nat.le_of_eq (fiber q hq).symm)
  have parts (t) (ht : g t%2=1) : A t%2=1 ∨ t ∈ bs := by
    have sign := character_sign n t u
    by_cases e : character n t u=k
    · left; simpa [A,slice,e] using ht
    · right; apply (mem_foldOddSupport _ _).mpr
      have en : character n t u= -k := by omega
      simpa [B,slice,en] using ht
  let W := reps.map (vxor n p) ++ U
  have inU {t} (s : InSpan U t) : InSpan W t :=
    span_of (fun q hq => .point (List.mem_append_right _ hq)) s
  have inc (t) (ht : t ∈ foldOddSupport g) : InSpan W (vxor n p t) := by
    rcases parts t ((mem_foldOddSupport _ _).mp ht) with ha|hb
    · exact inU ((flat t).mp ha)
    · obtain ⟨q,hq,e⟩ := cover t hb
      have hq' : InSpan W (vxor n p q) :=
        .point (List.mem_append_left _ (List.mem_map.mpr ⟨q,hq,rfl⟩))
      have joined := InSpan.add hq' (inU ((same q t).mp e))
      rwa [assoc,xor_twice] at joined
  have upper := coset_hRank_le (foldOddSupport g) W p inc
  apply Classical.byContradiction; intro high
  cases hr : reps with
  | nil =>
    have eq : W=U := by simp [W,hr]
    rw [eq,rU] at upper; omega
  | cons q rest =>
    have limit := rank_append (rest.map (vxor n p)) U
    rw [List.length_map] at limit
    let rem := rest.map (vxor n p) ++ U
    have eq : W = vxor n p q :: rem := by simp [W,rem,hr]
    rw [eq,rank_cons] at upper
    have len : rest.length ≤ 3 := by rw [hr,List.length_cons] at num; omega
    have outside : ¬ InSpan rem (vxor n p q) := by
      intro e; rw [if_pos e] at upper; change rank rem ≤ rest.length+rank U at limit; omega
    obtain ⟨y,on,off⟩ := separating rem (vxor n p q) outside
    have onU {t} (ht : InSpan U t) : character n t y=1 :=
      char_on_span (fun _ m => on _ (List.mem_append_right _ m)) ht
    have qmem := sub q (by rw [hr]; simp)
    let sg := -(character n p y)
    have signP := character_sign n p y
    have signS : sg=1 ∨ sg= -1 := by dsimp only [sg]; omega
    have contrast (t) (ht : g t%2=1) :
        character n t y=sg ↔ t ∈ bs ∧ tag t=tag q := by
      rw [char_add] at off
      rcases parts t ht with ha|hb
      · have line := onU ((flat t).mp ha); rw [char_add] at line
        have notB : t ∉ bs := by
          intro ob
          have hi := (mem_foldOddSupport B t).mp ob
          change slice n g u k t%2=1 at ha
          change slice n g u (-k) t%2=1 at hi
          unfold slice at ha hi; split at ha <;> split at hi <;> omega
        rcases signP with e|e <;> simp [sg,e,notB,e] at line ⊢ <;> omega
      · obtain ⟨r,hrep,tagr⟩ := cover t hb
        rw [hr] at hrep
        have line := onU ((same r t).mp tagr); rw [char_add] at line
        have sq := character_sign n q y
        have sr := character_sign n r y
        have st := character_sign n t y
        by_cases near : tag t=tag q
        · have together := onU ((same t q).mp near); rw [char_add] at together
          rcases signP with e|e <;> rcases sq with a|a <;> rcases st with z|z <;>
            simp [sg,e,a,z,near,hb] at together off ⊢
        · have inRest : r ∈ rest := by
            rcases List.mem_cons.mp hrep with e|m
            · exact (near (e ▸ tagr.symm)).elim
            · exact m
          have one := on (vxor n p r) (List.mem_append_left U (List.mem_map.mpr ⟨r,inRest,rfl⟩))
          rw [char_add] at one
          rcases signP with e|e <;> rcases sr with a|a <;> rcases st with z|z <;>
            simp [sg,e,a,z,near,hb] at line one ⊢
    have sideWeight : oddWeight (slice n g y sg) = 4 := by
      have eq (t) : slice n g y sg t%2 = if decide (tag t=tag q) then B t%2 else 0 := by
        by_cases odd : g t%2=1
        · have h := contrast t odd
          have bmem : t∈bs ↔ B t%2=1 := mem_foldOddSupport B t
          rw [bmem] at h
          by_cases tt : tag t=tag q
          · by_cases yy : character n t y=sg
            · simp [slice,tt,yy,odd,(h.mp yy).1]
            · have no : B t%2 ≠ 1 := fun e => yy (h.mpr ⟨e,tt⟩)
              have z : B t%2=0 := by omega
              simp [slice,tt,yy,z]
          · have yy : character n t y≠sg := fun e => tt (h.mp e).2
            simp [slice,tt,yy]
        · have z : g t%2=0 := by omega
          have bz : B t%2=0 := by unfold B slice; split <;> simp [z]
          unfold slice; split <;> simp [z,bz]
      unfold oddWeight; rw [funext eq,filtered_count]
      exact_mod_cast fiber q qmem
    have mm := odd_weight_minimum 3 _ (slice_half 8 g div y sg signS)
    change oddWeight (slice n g y sg)=0 ∨ 8 ≤ oddWeight (slice n g y sg) at mm
    omega

end Walsh64.WeightTwentyFourFibers
