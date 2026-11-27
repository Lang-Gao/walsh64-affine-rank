import Walsh64.WeightTwentyEightRank
import Walsh64.OddRankCode
import Walsh64.OddRankFrame

namespace Walsh64.OddRankLift
open PlaneRank CapHigh

def doubles {n} (f : Cube (n+1) → Int) :=
  (cubeList n).filter (fun t => decide (f (false,t)%2=1 ∧ f (true,t)%2=1))

private theorem masked_count {n} (f : Cube (n+1) → Int) (q : Cube n → Bool) :
    total n (fun t => if q t && decide (f (false,t)%2=1 ∧ f (true,t)%2=1) then 1 else 0) =
      ((doubles f).countP q : Int) := by
  have z := count_flags_list n (fun t => q t && decide (f (false,t)%2=1 ∧ f (true,t)%2=1))
  simpa only [doubles,List.countP_eq_length_filter,List.filter_filter] using z

theorem slice_minimum {n} (f : Cube n → Int) (flat : Flat64 n f) (x) (s : Int)
    (hs : s=1 ∨ s= -1) : oddWeight (slice n f x s)=0 ∨ 8≤oddWeight (slice n f x s) := by
  let g := fun t => f t-spike n 8 t
  have eq (t) : g t%2=f t%2 := by
    by_cases e : t=origin n
    · subst t; simp only [g,spike_origin]; omega
    · simp only [g,spike_off n 8 t e,Int.sub_zero]
  have dv : Divisible 16 g := by
    intro y; change walsh n (fun t => f t-spike n 8 t) y % 16=0
    rw [walsh_sub,walsh_spike]; rcases signs_of_square _ (flat y) with v|v <;> rw [v] <;> decide
  have a := odd_weight_minimum 3 _ (slice_half 8 g dv x s hs)
  have same : oddWeight (slice n g x s) = oddWeight (slice n f x s) := by
    apply congrArg (total n); funext t
    by_cases e : character n t x=s <;> simp [slice,e,eq]
  simpa only [same] using a

theorem doubled_cut {n} (f : Cube (n+1) → Int) (flat : Flat64 (n+1) f)
    (x : Cube n) (s : Int) (hs : s=1 ∨ s= -1)
    (away : ∀t, fold n f false t %2=1 → character n t x ≠ s) :
    let C := (doubles f).countP (fun t => decide (character n t x=s))
    C=0 ∨ 4≤C := by
  let q := fun t => decide (character n t x=s)
  let cut := slice (n+1) f (false,x) s
  let bits := fun t => if q t && decide (f (false,t)%2=1 ∧ f (true,t)%2=1) then (1:Int) else 0
  have count := masked_count f q
  change total n bits = ((doubles f).countP q : Int) at count
  have pt (t : Cube n) : cut (false,t)%2 + cut (true,t)%2 = 2*bits t := by
    by_cases e : character n t x=s
    · have no : (fold n f false t)%2≠1 := fun z => away t z e
      have a : f (false,t)%2=0 ∨ f (false,t)%2=1 := by omega
      have b : f (true,t)%2=0 ∨ f (true,t)%2=1 := by omega
      change (f (false,t) + f (true,t))%2≠1 at no
      rw [Int.add_emod] at no
      rcases a with h|h <;> rcases b with k|k <;> simp [cut,slice,character,e,bits,q,h,k] at no ⊢
    · simp [cut,slice,character,e,bits,q]
  have m := slice_minimum f flat (false,x) s hs
  change oddWeight cut=0 ∨ 8≤oddWeight cut at m
  have mass : oddWeight cut = 2 * ((doubles f).countP q : Int) := by
    unfold oddWeight; change total n _ + total n _ = _
    rw [←total_add,funext pt,total_mul,count]
  dsimp only; change (doubles f).countP q=0 ∨ 4≤(doubles f).countP q
  omega

private theorem point_weight (a b : Int) : (a+b)%2 + 2*((a%2)*(b%2)) = a%2 + b%2 := by
  have x : a%2=0 ∨ a%2=1 := by omega
  have y : b%2=0 ∨ b%2=1 := by omega
  rw [Int.add_emod]; rcases x with h|h <;> rcases y with k|k <;> rw [h,k] <;> decide

theorem folded_weight {n} (f : Cube (n+1) → Int) :
    oddWeight (fold n f false) + 2*pairSum (n+1) (fun t => f t%2) (headDir n) = oddWeight f := by
  rw [head_pairs]; unfold oddWeight
  change total n _ + 2*total n _ = total n _ + total n _
  rw [← total_mul,←total_add,←total_add]; apply congrArg (total n); funext t
  exact point_weight _ _

theorem doubles_length {n} (f : Cube (n+1) → Int) :
    ((doubles f).length : Int) = pairSum (n+1) (fun t => f t%2) (headDir n) := by
  rw [head_pairs]
  have eq (t : Cube n) : (if true && decide (f (false,t)%2=1 ∧ f (true,t)%2=1) then (1:Int) else 0)
      = f (false,t)%2 * (f (true,t)%2) := by
    have x : f (false,t)%2=0 ∨ f (false,t)%2=1 := by omega
    have y : f (true,t)%2=0 ∨ f (true,t)%2=1 := by omega
    rcases x with h|h <;> rcases y with k|k <;> simp [h,k]
  have a := masked_count f (fun _ => true)
  rw [funext eq] at a
  simpa using a.symm

/-- Every projected hyperplane cut in the doubled fibers has minimum
nonzero size four. The quotient kills the homogeneous span of the odd fibers. -/
theorem projected_cuts {n} (f : Cube (n+1) → Int) (flat : Flat64 (n+1) f) :
    let E := foldOddSupport (fold n f false)
    let U := E.map lift
    let proj := SpanQuotient.proj U
    let cuts := ((doubles f).map lift).map proj
    ∀ y, let C := cuts.countP (fun t => decide (character _ t y = -1))
         C=0 ∨ 4≤C := by
  let E := foldOddSupport (fold n f false)
  let U := E.map lift
  let proj := SpanQuotient.proj U
  dsimp only
  intro y
  obtain ⟨⟨b,x⟩,law⟩ := CapMiddle.pull_character proj (SpanQuotient.linear U) y
  let s : Int := if b then 1 else -1
  have hs : s=1 ∨ s= -1 := by cases b <;> simp [s]
  have pull (t : Cube n) : character _ (proj (lift t)) y = -1 ↔ character n t x=s := by
    rw [←law]; cases b <;> simp [lift,character,s]
  have away (t : Cube n) (odd : fold n f false t%2=1) : character n t x ≠ s := by
    intro hit
    have mem : t ∈ E := (mem_foldOddSupport _ _).mpr odd
    have zero : proj (lift t) = origin _ := (SpanQuotient.kernel U _).mpr (.point (List.mem_map.mpr ⟨t,mem,rfl⟩))
    have h := (pull t).mpr hit
    rw [zero,char_zero] at h; contradiction
  have cut := doubled_cut f flat x s hs away
  dsimp only at cut ⊢
  change (((doubles f).map lift).map proj).countP _ = 0 ∨ 4 ≤ (((doubles f).map lift).map proj).countP _
  simp only [List.countP_map,Function.comp_def]
  have eq : (fun t => decide (character _ (proj (lift t)) y = -1)) =
      (fun t => decide (character n t x = s)) := by
    funext t; exact decide_eq_decide.mpr (pull t)
  rw [eq]; exact cut

/-- Fold along a two-, four- or six-pair direction of the actual odd
support. The homogeneous rank cost is at most half the number of pairs. -/
theorem fold_smaller {n} (g : Cube (n+1) → Int) (flat : Flat64 (n+1) g)
    (d : Cube (n+1)) (hd : d≠origin (n+1)) (j : Int)
    (eq : pairSum (n+1) (fun t=>g t%2) d=j) (small : j=2 ∨ j=4 ∨ j=6) :
    ∃ h : Cube n → Int, Flat64 n h ∧ oddWeight h=oddWeight g-2*j ∧
      hRank (foldOddSupport g) ≤ hRank (foldOddSupport h)+j.toNat/2 := by
  let c := chooseAxis n d hd
  let f := fun t => g (c.pos t)
  let h := fold n f false
  let E := foldOddSupport h
  let P := doubles f
  let U := E.map lift
  let L := (P.map lift).map (SpanQuotient.proj U)
  have ff : Flat64 (n+1) f := by intro x; simp only [f,frame_walsh]; exact flat _
  have je : pairSum (n+1) (fun t => f t%2) (headDir n)=j := by
    have e := frame_pairs c (fun t => g t%2) (headDir n) (head_nonzero n)
    rw [frame_head,eq] at e
    exact e
  have ps : (P.length : Int) = j := (doubles_length f).trans je
  have sz : L.length=P.length := by simp [L]
  have bound := OddRankCode.small_cut_rank L (by omega) (projected_cuts f ff)
  have up := SpanQuotient.rank_bound U (P.map lift)
  have lower := OddRankFrame.frame_rank c g
  change hRank (foldOddSupport g) ≤ 1+hRank (P++E) at lower
  have sum : hRank (P++E) ≤ hRank E + rank L := by
    simpa only [hRank,List.map_append,L,U] using up
  refine ⟨h,flat_fold n f 64 ff false,?_,?_⟩
  · have w := folded_weight f
    rw [je] at w
    have org : oddWeight f=oddWeight g := frame_total c (fun t=>g t%2)
    change oddWeight (fold n f false)=_
    omega
  · change hRank (foldOddSupport g) ≤ hRank E+j.toNat/2
    omega

end Walsh64.OddRankLift