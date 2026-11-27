import Walsh64.CapHigh
import Walsh64.PlaneRank
import Walsh64.PairedSpectrum

namespace Walsh64.CapTwentyFour

open CapHigh PlaneRank

private theorem comm (n) (a b : Cube n) : vxor n a b = vxor n b a := by
  induction n with
  | zero => rfl
  | succ n ih => obtain ⟨a,u⟩ := a; obtain ⟨b,v⟩ := b; simp [vxor,Bool.xor_comm,ih u v]

private theorem assoc (n) (a b c : Cube n) : vxor n (vxor n a b) c = vxor n a (vxor n b c) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a,u⟩ := a; obtain ⟨b,v⟩ := b; obtain ⟨c,w⟩ := c
    simp [vxor,Bool.xor_assoc,ih u v w]

private theorem zero_add (n) (t : Cube n) : vxor n (origin n) t = t := by
  induction n with
  | zero => cases t; rfl
  | succ n ih => obtain ⟨a,t⟩ := t; simp [vxor,origin,ih]

def OddPeriod {n} (g : Cube n → Int) (d : Cube n) : Prop :=
  ∀ t, g (vxor n d t) % 2 = g t % 2

private theorem zero_at {n} (g : Cube n → Int) (hg : oddWeight g = 0) (t : Cube n) : g t % 2 = 0 := by
  by_cases h : g t % 2 = 1
  · have small : total n (indicatorAt t) ≤ oddWeight g := by
      apply total_mono; intro v; by_cases hv : v = t
      · subst v; simp [indicatorAt,h]
      · simp [indicatorAt,hv]; omega
    rw [indicator_total] at small; omega
  · omega

private theorem switch {n d} (c : Axis n d) (b : Bool) (u : Cube n) :
    c.pos (!b,u) = vxor (n+1) d (c.pos (b,u)) := by
  calc
    c.pos (!b,u) = vxor (n+1) (c.pos (b,u)) (vxor (n+1) (c.pos (false,u)) (c.pos (true,u))) := by
      cases b <;> simp only [Bool.not_false,Bool.not_true,xor_twice,xor_sandwich]
    _ = vxor (n+1) (c.pos (b,u)) d := congrArg (vxor (n+1) _) (c.axis u)
    _ = _ := comm _ _ _

/-- At minimum weight every difference of two odd positions is a period.
Folding in that direction cancels at least the chosen pair. The resulting
weight lies strictly below the same divisibility minimum. -/
theorem minimum_period {n} (h : Nat) (g : Cube n → Int)
    (div : Divisible ((2:Int)^h) g) (wt : oddWeight g = (2:Int)^h)
    (p q : Cube n) (hp : g p % 2 = 1) (hq : g q % 2 = 1) :
    OddPeriod g (vxor n p q) := by
  by_cases same : p = q
  · rw [(xor_origin_iff _ _ _).mpr same]
    intro t; rw [zero_add]
  cases n with
  | zero => cases p; cases q; contradiction
  | succ n =>
    let d := vxor (n+1) p q
    let c := chooseAxis n d (fun z => same ((xor_origin_iff _ _ _).mp z))
    let v := fun t => g (c.pos t)
    let v' := fold n v false
    obtain ⟨⟨b,w⟩,_,he⟩ := List.mem_map.mp (c.perm.symm.mem_iff.mp (cube_mem _ p))
    have he' : c.pos (!b,w) = q := by rw [switch,he]; exact (comm _ d p).trans (xor_twice _ _ _)
    have pair : v (false,w) % 2 = 1 ∧ v (true,w) % 2 = 1 := by
      cases b <;> simp_all [v]
    have lower (t) : v' t % 2 + indicatorAt w t ≤ v (false,t)%2 + v (true,t)%2 := by
      simp only [v',fold,Bool.false_eq_true,↓reduceIte]
      by_cases same : t = w
      · subst t; simp only [indicatorAt,if_pos rfl]; omega
      · simp only [indicatorAt,if_neg same,Int.add_zero]; omega
    have le := total_mono _ _ _ lower
    rw [total_add,indicator_total,total_add] at le
    have weight := (frame_total c (fun t => g t % 2)).trans wt
    change total n (fun t => v (false,t)%2) + total n (fun t => v (true,t)%2) = _ at weight
    have small : oddWeight v' < (2:Int)^h := by unfold oddWeight; omega
    have dv' : Divisible ((2:Int)^h) v' := by
      intro y; change walsh n (fold n v false) y % _ = 0; rw [walsh_fold]
      change walsh (n+1) (fun t => g (c.pos t)) _ % _ = 0; rw [frame_walsh]; exact div _
    have z := (odd_weight_minimum h v' dv').resolve_right (Int.not_le.mpr small)
    intro t
    obtain ⟨⟨b,u⟩,_,rfl⟩ := List.mem_map.mp (c.perm.symm.mem_iff.mp (cube_mem _ t))
    change g (vxor _ d (c.pos (b,u))) % 2 = g (c.pos (b,u)) % 2
    rw [← switch]
    have zh := zero_at v' z u
    change (v (false,u) + v (true,u))%2 = 0 at zh
    change v (!b,u)%2 = v (b,u)%2
    cases b <;> simp only [Bool.not_false,Bool.not_true] <;> omega

private theorem count_odd {n} (g : Cube n → Int) : ((foldOddSupport g).length : Int) = oddWeight g := by
  let k := fun t => decide (g t % 2 = 1)
  have h : total n (fun t => if k t then 1 else 0) = ((foldOddSupport g).length : Int) := by
    simpa only [k,foldOddSupport,List.countP_eq_length_filter] using count_flags_list n k
  rw [← h]; apply congrArg (total n); funext t; by_cases ht : g t % 2 = 1 <;> simp [k,ht] <;> omega

/-- The support is a translate of the indicated linear subspace. -/
def AffineFlat {n} (g : Cube n → Int) (h : Nat) : Prop :=
  ∃ (p : Cube n) (U : List (Cube n)), rank U = h ∧
    ∀ t, g t % 2 = 1 ↔ InSpan U (vxor n p t)

/-- Equality in the odd-support lower bound characterizes affine flats
in every dimension and at every power of two. -/
theorem minimum_flat {n} (h : Nat) (g : Cube n → Int) (div : Divisible ((2:Int)^h) g)
    (wt : oddWeight g = (2:Int)^h) : AffineFlat g h := by
  let S := foldOddSupport g
  have length : S.length = 2^h := by
    have z := (count_odd g).trans wt
    change (S.length : Int) = (2:Int)^h at z
    exact_mod_cast z
  have pos : 0 < S.length := length ▸ Nat.pow_pos (by decide : 0 < 2)
  obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil S (by intro z; simp [z] at pos)
  have pp := (mem_foldOddSupport g p).mp hp
  let U := S.map (vxor n p)
  have memU (t : Cube n) : t ∈ U ↔ g (vxor n p t) % 2 = 1 := by
    constructor
    · intro ht
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
      rw [xor_twice]; exact (mem_foldOddSupport g _).mp ha
    · intro ht
      exact List.mem_map.mpr ⟨_,(mem_foldOddSupport g _).mpr ht,xor_twice _ _ _⟩
  have period {t} (ht : InSpan U t) : OddPeriod g t := by
    induction ht with
    | zero => intro x; rw [zero_add]
    | @point t ht =>
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
      exact minimum_period h g div wt _ _ pp ((mem_foldOddSupport g _).mp ha)
    | add _ _ ih jh =>
      intro x; rw [assoc,ih,jh]
  have span_mem (t : Cube n) : InSpan U t ↔ t ∈ U := by
    constructor
    · intro ht; apply (memU t).mpr
      rw [comm,period ht p]; exact pp
    · exact InSpan.point
  have nd : U.Nodup := by
    apply List.Pairwise.map (R := fun a b : Cube n => a ≠ b)
    · intro a b ne eq
      exact ne (by simpa only [xor_twice] using congrArg (vxor n p) eq)
    · exact (cube_nodup n).filter _
  have hi := length_bound (elements U) U (elements_nodup U) (fun t ht => (span_mem t).mp ((mem_elements U t).mp ht))
  have lo := length_bound U (elements U) nd (fun t ht => (mem_elements U t).mpr (.point ht))
  have card : U.length = 2^h := (List.length_map ..).trans length
  rw [elements_length,card] at hi lo
  refine ⟨p,U,?_,?_⟩
  · exact Nat.le_antisymm ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp hi)
      ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp lo)
  · intro t; rw [span_mem,memU,xor_twice]

/-- Subtracting the correctly scaled origin spike gives a 16-divisible
array with exactly the same odd positions. -/
theorem sixteen_flat {n} (g : Cube n → Int) (flat : Flat64 n g)
    (wt : oddWeight g = 16) : AffineFlat g 4 := by
  let z := fun t => g t - spike n 8 t
  have same (t) : z t % 2 = g t % 2 := by
    by_cases h : t=origin n
    · subst t; simp only [z,spike_origin]; omega
    · simp only [z,spike_off _ _ _ h,Int.sub_zero]
  have eq : oddWeight z = oddWeight g := congrArg (total n) (funext same)
  have div : Divisible 16 z := by
    intro x; change walsh n (fun t => g t - spike n 8 t) x % 16 = 0
    rw [walsh_sub,walsh_spike]; rcases signs_of_square _ (flat x) with h|h <;> rw [h] <;> decide
  obtain ⟨p,U,rankU,points⟩ := minimum_flat 4 z div (eq.trans wt)
  exact ⟨p,U,rankU,fun t => (same t) ▸ points t⟩

/-- For a 24-pair direction in an actual 64-point signed flat spectrum,
the singleton positions of both restriction branches form the same
translate of a rank-four linear subspace. -/
theorem direction_flat {n} (f : Cube (n+1) → Int) (hw : CubeWitness (n+1) f)
    (d : Cube (n+1)) (hd : d ≠ origin (n+1))
    (pairs : pairSum (n+1) (fun p => atMag 1 (f p)) d = 24) :
    let c := chooseAxis n d hd
    let g := fun t => f (c.pos t)
    ∃ (p : Cube n) (U : List (Cube n)), rank U = 4 ∧
      ∀ b t, fold n g b t % 2 = 1 ↔ InSpan U (vxor n p t) := by
  dsimp only
  let c := chooseAxis n d hd
  let g := fun t => f (c.pos t)
  have hw' := frame_witness c f hw
  have frame := frame_pairs c (fun t => atMag 1 (f t)) (headDir n) (head_nonzero n)
  rw [frame_head,head_pairs] at frame
  change pairsAt n 1 g = _ at frame
  have h := first_fold n g hw'.2.1 hw'.2.2.2 false
  have eq : oddWeight (fold n g false) = countMag n 1 (fold n g false) := by
    apply congrArg (total n); funext t
    rcases hw'.2.1 (false,t) with l|l|l <;> rcases hw'.2.1 (true,t) with r|r|r <;>
      simp [fold,g,l,r,atMag]
  have wt : oddWeight (fold n g false) = 16 := by omega
  obtain ⟨p,U,rU,on⟩ := sixteen_flat _ (flat_fold n g 64 hw'.2.2.2 false) wt
  refine ⟨p,U,rU,?_⟩
  intro b t
  change fold n g b t % 2 = 1 ↔ _
  have same : fold n g b t % 2 = fold n g false t % 2 := by
    cases b <;> simp only [fold,Bool.false_eq_true,↓reduceIte] <;> omega
  rw [same]; exact on t

open VisibleRank (rank_le_length interpolate)

def firstFive : List (Fin 5) := [0,1,2,3,4]

def sumFive (t : Fin 5 → Int) := t 0 + t 1 + t 2 + t 3 + t 4

private theorem enumFive (i : Fin 5) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega

private theorem isolated_sum (t : Fin 5 → Int) (i : Fin 5) :
    sumFive (fun j => t j * (if j=i then -1 else 1)) = sumFive t - 2*t i := by
  rcases enumFive i with rfl|rfl|rfl|rfl|rfl <;> simp [sumFive] <;> omega

/-- Six paired buckets contribute four times a coefficient 0 or ±1
after their internal characters have been fixed. -/
def sixValue {Y : Type} {k} (u : Y → Int) (v : Y → Fin 5 → Int) (w : Y → Int)
    (site : Fin 5 → Cube k) (last : Cube k) (a : Y) (x : Cube k) : Int :=
  u a + 4*(sumFive (fun i => v a i * character k (site i) x) + w a * character k last x)

/-- The projected rank of six pairs of distinct positions is at most four.
The coefficients of each pair can be activated at some internal character.
All ambient sums, with the internal character held fixed, have amplitude eight. -/
theorem six_bucket_rank {Y : Type} {k} (u : Y → Int) (v : Y → Fin 5 → Int) (w : Y → Int)
    (site : Fin 5 → Cube k) (last : Cube k)
    (vals : ∀ a i, v a i = 0 ∨ v a i = 1 ∨ v a i = -1)
    (lastVals : ∀ a, w a = 0 ∨ w a = 1 ∨ w a = -1)
    (visible : ∀ i, ∃ a, v a i ≠ 0) (lastVisible : ∃ a, w a ≠ 0)
    (flat : ∀ a x, sixValue u v w site last a x = 8 ∨ sixValue u v w site last a x = -8) :
    rank (last :: firstFive.map site) ≤ 4 := by
  classical
  have atZero (a) : sixValue u v w site last a (origin k) = u a + 4*(sumFive (v a) + w a) := by
    simp [sixValue,char_at_origin]
  have yep (a : Fin 5) : a ∈ firstFive := by
    rcases enumFive a with rfl|rfl|rfl|rfl|rfl <;> decide
  have inSpan : InSpan (firstFive.map site) last := by
    apply Classical.byContradiction
    intro bad
    obtain ⟨x,h,xneg⟩ := separating _ _ bad
    have on (i) : character k (site i) x = 1 := h _ (List.mem_map.mpr ⟨i,yep i,rfl⟩)
    obtain ⟨a,ha⟩ := lastVisible
    have zero := flat a (origin k); rw [atZero] at zero
    have atX : sixValue u v w site last a x = u a + 4*(sumFive (v a) - w a) := by
      simp [sixValue,on,xneg,Int.sub_eq_add_neg]
    have next := flat a x; rw [atX] at next
    have val := lastVals a; omega
  rw [rank_cons,if_pos inSpan,Nat.add_zero]
  apply Classical.byContradiction
  intro bad
  have sm := rank_le_length (firstFive.map site)
  have five : rank (firstFive.map site) = firstFive.length := by
    simp only [List.length_map] at sm; change _ ≤ 5 at sm; change _ = 5; omega
  have assign (t : Fin 5 → Int) (signs : ∀ i, t i = 1 ∨ t i = -1) :
      ∃ x, ∀ i, character k (site i) x = t i := by
    obtain ⟨x,hx⟩ := interpolate firstFive site t five signs
    exact ⟨x,fun i => hx i (yep i)⟩
  have sync (a : Y) (i : Fin 5) : v a i = 0 ↔ w a = 0 := by
    let t := fun j : Fin 5 => if j=i then (-1:Int) else 1
    obtain ⟨x,hx⟩ := assign t (fun j => by dsimp only [t]; split <;> simp)
    have atX (a) : sixValue u v w site last a x =
        u a + 4*(sumFive (v a) - 2*v a i + w a * character k last x) := by
      simp only [sixValue,hx,t,isolated_sum]
    have flips : character k last x = -1 := by
      rcases character_sign k last x with pos|neg
      · obtain ⟨b,hb⟩ := visible i
        have z := flat b (origin k); rw [atZero] at z
        have h := flat b x; rw [atX,pos,Int.mul_one] at h
        have s := vals b i; omega
      · exact neg
    have z := flat a (origin k); rw [atZero] at z
    have f := flat a x; rw [atX,flips] at f
    have s := vals a i; have r := lastVals a; omega
  obtain ⟨a,hit⟩ := lastVisible
  have active (i) : v a i = 1 ∨ v a i = -1 :=
    (vals a i).resolve_left (fun e => hit ((sync a i).mp e))
  obtain ⟨x,hx⟩ := assign (v a) active
  obtain ⟨y,hy⟩ := assign (fun i => -v a i) (fun i => by rcases active i with p|p <;> simp [p])
  have plus (i) : v a i * character k (site i) x = 1 := by
    rw [hx]; rcases active i with p|p <;> rw [p] <;> decide
  have minus (i) : v a i * character k (site i) y = -1 := by
    rw [hy]; rcases active i with p|p <;> rw [p] <;> decide
  have px := flat a x; have py := flat a y
  simp only [sixValue,sumFive,plus] at px
  simp only [sixValue,sumFive,minus] at py
  rcases lastVals a with h|h|h <;> rcases character_sign k last x with l|l <;>
    rcases character_sign k last y with r|r <;> rw [l,h] at px <;> rw [r,h] at py <;> omega

/-- A 24-pair direction bounds the full homogeneous quotient rank by
5+4+4. This applies to the original witness in any ambient dimension. -/
theorem dimension_of_twenty_four {n} (f : Cube (n+1) → Int) (hw : CubeWitness (n+1) f)
    (d : Cube (n+1)) (hd : d ≠ origin (n+1))
    (pairs : pairSum (n+1) (fun p => atMag 1 (f p)) d = 24) : n+1 ≤ 13 := by
  obtain ⟨g,rows⟩ := CapTen.direction_rows f hw d hd 24 pairs
  have odd := CapMiddle.odd_of_weight rows (by decide)
  have wt : oddWeight (g false) = 16 := rows.weight
  obtain ⟨p,U,rankU,points⟩ := sixteen_flat _ (rows.flat false) wt
  have inner := coset_hRank_le (foldOddSupport (g false)) U p (fun t ht =>
    (points t).mp ((mem_foldOddSupport _ _).mp ht))
  rw [rankU] at inner
  have each (b : Bool) : CapMiddle.outerRank (foldOddSupport (g false)) (foldDoubleSupport (g b)) ≤ 4 := by
    obtain ⟨w,hw⟩ := odd
    have h := PairedSpectrum.outer_budget (rows.flat b) (rows.values b) ⟨w,by rw [rows.common]; exact hw⟩
    rw [CapMiddle.common_odd_list rows b] at h
    have dbl := rows.doubles b
    rw [← CapMiddle.doubles_length] at dbl
    omega
  have size := CapMiddle.joint_rank_bound rows odd
  have lo := each false
  have hi := each true
  omega

theorem no_twenty_four_15 (f : Cube 15 → Int) (hw : CubeWitness 15 f)
    (d : Cube 15) (hd : d ≠ origin 15) :
    pairSum 15 (fun p => atMag 1 (f p)) d ≠ 24 := by
  intro h
  have bound := dimension_of_twenty_four (n := 14) f hw d hd h
  omega

end Walsh64.CapTwentyFour
