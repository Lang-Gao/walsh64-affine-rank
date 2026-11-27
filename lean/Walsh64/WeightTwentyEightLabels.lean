import Walsh64.WeightTwentyFourEndpoint
import Walsh64.WeightTwentyEightRank

namespace Walsh64.WeightTwentyEightLabels

open CapHigh PlaneRank

/-- Sum of the integer coefficients in each fiber of a coordinate map. -/
def push {n k} (tag : Cube n → Cube k) (g : Cube n → Int) (z : Cube k) : Int :=
  total n (fun p => if tag p=z then g p else 0)

theorem fiber_sum {n k} (tag : Cube n → Cube k) (g : Cube n → Int) (w : Cube k → Int) :
    total k (fun z => push tag g z * w z) = total n (fun p => g p * w (tag p)) := by
  induction n with
  | zero =>
    change total k (fun z => (if tag ()=z then g () else 0)*w z) = _
    have eq (z) : (if tag ()=z then g () else 0)*w z = (g ()*w (tag ())) * indicatorAt (tag ()) z := by
      by_cases e : tag ()=z
      · subst z; simp [indicatorAt]
      · simp [indicatorAt,e,Ne.symm e]
    rw [funext eq,total_mul,indicator_total,Int.mul_one]
    rfl
  | succ n ih =>
    have eq (z) : push tag g z * w z =
        push (fun p => tag (false,p)) (fun p => g (false,p)) z * w z +
        push (fun p => tag (true,p)) (fun p => g (true,p)) z * w z := by
      change (_+_)*_ = _; rw [Int.add_mul]; rfl
    rw [funext eq,total_add,ih,ih]; rfl

theorem push_div {n k} (tag : Cube n → Cube k)
    (linear : ∀ p q, tag (vxor n p q) = vxor k (tag p) (tag q))
    (m : Int) (g : Cube n → Int) (div : Divisible m g) : Divisible m (push tag g) := by
  intro y
  obtain ⟨x,hx⟩ := CapMiddle.pull_character tag linear y
  have eq : walsh k (push tag g) y = walsh n g x := by
    rw [walsh_expansion,←total_list,walsh_expansion,←total_list,fiber_sum]
    simp only [hx]
  rw [eq]; exact div x

theorem push_nonneg {n k} (tag : Cube n → Cube k) (g : Cube n → Int) (pos : ∀ t, 0 ≤ g t)
    (z) : 0 ≤ push tag g z := by
  rw [←total_zero n]; apply total_mono; intro p; split <;> simp [pos]

theorem push_total {n k} (tag : Cube n → Cube k) (g : Cube n → Int) : total k (push tag g) = total n g := by
  simpa using fiber_sum tag g (fun _ => 1)

private theorem odd_mass {n} (g : Cube n → Int) (test : Cube n → Bool) :
    total n (fun t => if test t then g t%2 else 0) = (((foldOddSupport g).filter test).length : Int) := by
  let both := fun t => test t && decide (g t % 2 = 1)
  have flags := count_flags_list n both
  have eq (t) : (if both t then (1:Int) else 0) = if test t then g t % 2 else 0 := by
    cases h : test t <;> by_cases k : g t%2=1 <;> simp [both,h,k] <;> omega
  rw [funext eq] at flags
  simpa only [foldOddSupport,List.filter_filter,List.countP_eq_length_filter,both] using flags

theorem push_residue {n k} (tag : Cube n → Cube k) (g : Cube n → Int) (z) :
    push tag g z % 2 = push tag (fun p => g p%2) z % 2 := by
  apply sum_parity; intro t
  by_cases eq : tag t=z <;> simp [eq]

theorem push_add {n k} (tag : Cube n → Cube k) (f g : Cube n → Int) (z) :
    push tag (fun p => f p + g p) z = push tag f z + push tag g z := by
  unfold push; rw [←total_add]; apply congrArg (total n); funext p
  by_cases h : tag p=z <;> simp [h]

/-- A binary octad is contained in a three-dimensional affine flat. If
a ten-point label set has affine rank at least four, it has an affine
cut isolating an exterior label from the whole octad. -/
theorem exclude_octad {k} (μ j : Cube k → Int)
    (binary : ∀ p, μ p=0 ∨ μ p=1) (weight : total k μ = 10)
    (high : 5 ≤ hRank (foldSupport μ))
    (cut : ∀ (y : Cube k) (s : Int), (s=1 ∨ s= -1) →
       let c := total k (fun z => if character k z y=s then μ z else 0)
       c=0 ∨ c=4 ∨ c=6 ∨ c=10)
    (div : Divisible 8 j) (sub : ∀z, j z%2 ≤ μ z)
    (hit : ∃z, j z%2 = 1) : False := by
  have bound := total_mono k _ _ sub
  change oddWeight j ≤ total k μ at bound
  have min := odd_weight_minimum 3 _ div
  obtain ⟨z,hz⟩ := hit
  have pos : 1 ≤ oddWeight j := by
    rw [← indicator_total z]; apply total_mono; intro t
    by_cases e : t=z <;> simp [indicatorAt,e,hz] <;> omega
  have ev := even_weight j 4 div
  have no := no_ten k j div
  have eight : oddWeight j=8 := by change oddWeight j=0 ∨ 8 ≤ oddWeight j at min; omega
  obtain ⟨p,U,rankU,flat⟩ := CapTwentyFour.minimum_flat 3 j div eight
  let E := foldOddSupport j
  have rb := coset_hRank_le E U p (fun t ht => (flat t).mp ((mem_foldOddSupport j t).mp ht))
  have ext : ∃ t ∈ foldSupport μ, ¬ InSpan (E.map lift) (lift t) := by
    apply Classical.byContradiction; intro noP
    have le : hRank (foldSupport μ) ≤ hRank E := by
      apply rank_mono; intro q hq
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hq
      exact Classical.byContradiction (fun bad => noP ⟨t,ht,bad⟩)
    omega
  obtain ⟨t,ht,ext⟩ := ext
  obtain ⟨⟨b,y⟩,on,off⟩ := separating _ _ ext
  let s : Int := if b then -1 else 1
  have sign : s=1 ∨ s= -1 := by cases b <;> decide
  have inner (v) (hv : j v%2=1) : character k v y=s := by
    have a := on (lift v) (List.mem_map.mpr ⟨v,(mem_foldOddSupport j v).mpr hv,rfl⟩)
    cases b <;> simp [character,lift,s] at a ⊢ <;> omega
  have out : character k t y ≠ s := by
    cases b <;> simp_all [character,lift,s]
  let c := fun v => if character k v y=s then μ v else 0
  have lo : oddWeight j ≤ total k c := by
    apply total_mono; intro v; by_cases h : j v%2=1
    · simp [c,inner v h]; exact sub v
    · have z : j v%2=0 := by omega
      rcases binary v with h|h <;> simp [c,z,h] <;> split <;> decide
  have hi : total k c+1 ≤ total k μ := by
    rw [←indicator_total t,←total_add]; apply total_mono; intro v
    by_cases e : v=t
    · subst v; have nv := (mem_foldSupport μ t).mp ht
      have one := (binary t).resolve_left nv
      simp [indicatorAt,c,out,one]
    · rcases binary v with h|h <;> simp [c,indicatorAt,e,h] <;> split <;> decide
  have cases := cut y s sign
  change total k c=0 ∨ total k c=4 ∨ total k c=6 ∨ total k c=10 at cases
  omega

private theorem push_cut_add {n k} (tag : Cube n → Cube k) (f : Cube n → Int)
    (x : Cube n) (s : Int) (hs : s=1 ∨ s= -1) (z) :
    push tag (slice n f x s) z + push tag (slice n f x (-s)) z = push tag f z := by
  rw [←push_add]; apply congrArg (fun q => push tag q z); funext p
  rcases character_sign n p x with h|h <;> rcases hs with rfl|rfl <;> simp [slice,h]

private theorem push_at {n k} (tag : Cube n → Cube k) (f : Cube n → Int)
    (pos : ∀ t,0≤ f t) (t : Cube n) (hit : f t=1) : 1 ≤ push tag f (tag t) := by
  rw [←indicator_total t]; apply total_mono; intro p
  by_cases eq : p=t
  · subst p; simp [indicatorAt,hit]
  · simp [indicatorAt,eq]; split <;> simp [pos]

/-- Cutting a pair in a projected double fiber gives a nonempty
8-divisible projected odd support lying in the ten label positions. -/
theorem label_row {n k} (tag : Cube n → Cube k)
    (lin : ∀ t q,tag (vxor n t q)=vxor k (tag t) (tag q))
    (g : Cube n → Int) (div : Divisible 16 g) (u : Cube n) (sg : Int) (hs : sg=1 ∨ sg= -1)
    (zA : Cube k) (oneA : ∀t,slice n g u sg t%2=1 → tag t=zA)
    (μ : Cube k → Int) (binary : ∀z,μ z=0 ∨ μ z=1) (weight : total k μ=10)
    (mass : ∀ z,push tag (fun t => slice n g u (-sg) t%2) z = 2*μ z) :
    ∃ j : Cube k → Int, Divisible 8 j ∧ (∀z,j z%2 ≤ μ z) ∧ ∃ z, j z%2=1 := by
  let A := slice n g u sg
  let B := slice n g u (-sg)
  let b := fun t => B t%2
  have positive (t) : 0≤b t := by dsimp [b]; omega
  have has : ∃ z,μ z=1 := by
    apply Classical.byContradiction; intro no
    have dead : μ = fun _ => 0 := funext (fun t => (binary t).resolve_right (fun h => no ⟨t,h⟩))
    rw [dead,total_zero] at weight; omega
  obtain ⟨z,hz⟩ := has
  let fiber := (foldOddSupport B).filter (fun t => decide (tag t=z))
  have len : fiber.length=2 := by
    have e := odd_mass B (fun t => decide (tag t=z)); simp only [decide_eq_true_eq] at e
    have m := mass z; rw [hz] at m
    change push tag b z = _ at m
    change push tag b z = (fiber.length:Int) at e
    omega
  have nd : fiber.Nodup := ((cube_nodup n).filter _).filter _
  obtain ⟨p,q,pq,mp,mq⟩ : ∃p q,p≠q ∧ p∈fiber ∧ q∈fiber := by
    cases e : fiber with
    | nil => simp [e] at len
    | cons p ps =>
      cases es : ps with
      | nil => simp [e,es] at len
      | cons q tail =>
        rw [e,es] at nd; exact ⟨p,q,fun eq => (List.nodup_cons.mp nd).1 (by simp [eq]),by simp,by simp⟩
  have dec (t) (ht : t∈fiber) : b t=1 ∧ tag t=z := by
    have h := List.mem_filter.mp ht; exact ⟨(mem_foldOddSupport B t).mp h.1,by simpa using h.2⟩
  obtain ⟨px,pz⟩ := dec p mp
  obtain ⟨qx,qz⟩ := dec q mq
  obtain ⟨x,diff⟩ := separates n p q pq
  let s := character n p x
  have sign := character_sign n p x
  change s=1 ∨ s= -1 at sign
  have other : character n q x = -s := by
    have qq := character_sign n q x
    change s ≠ character n q x at diff; omega
  let sel := fun r : Int => slice n b x r
  have nn (r) (t) : 0≤sel r t := by dsimp only [sel,slice]; split <;> simp [positive]
  have lower : 1 ≤ push tag (sel s) z := by
    rw [←pz]; apply push_at _ _ (nn s); simp [sel,slice,s,px]
  have lower' : 1 ≤ push tag (sel (-s)) z := by
    rw [←qz]; apply push_at _ _ (nn _); simp [sel,slice,other,qx]
  have both (v) := push_cut_add tag b x s sign v
  have bound (v) := push_nonneg tag _ (nn (-s)) v
  change ∀ v, push tag (sel s) v + push tag (sel (-s)) v = push tag b v at both
  have mz := mass z
  change push tag b z = _ at mz
  have here : push tag (sel s) z=1 := by have h := both z; omega
  let j := push tag (slice n g x s)
  have modJ (v) : j v%2 = push tag (sel s) v%2 := by
    let a := slice n A x s
    have splitG : slice n g x s = fun t => a t + slice n B x s t := by
      funext t; rcases character_sign n t u with h|h <;> rcases hs with h'|h' <;>
        simp [a,A,B,slice,h,h'] <;> split <;> simp
    change push tag (slice n g x s) v%2=_
    rw [splitG,push_add]
    have zero : push tag a v%2=0 := by
      rw [push_residue]
      by_cases hit : v=zA
      · subst v
        have eq (t) : (if tag t=zA then a t%2 else 0)=a t%2 := by
          by_cases e : tag t=zA
          · simp [e]
          · have no : a t%2≠1 := by
              intro live; unfold a slice at live
              split at live
              · exact e (oneA t live)
              · contradiction
            simp [e]; omega
        unfold push; rw [funext eq]; exact even_weight a 2 (slice_half 4 A (slice_half 8 g div u sg hs) x s sign)
      · have eq (t) : (if tag t=v then a t%2 else 0)=0 := by
          by_cases e : tag t=v
          · have no : a t%2≠1 := by
              intro live; unfold a slice at live
              split at live
              · exact hit (e.symm.trans (oneA t live))
              · contradiction
            simp [e]; omega
          · simp [e]
        unfold push; rw [funext eq,total_zero]; decide
    rw [Int.add_emod,zero,push_residue tag (slice n B x s),Int.zero_add,Int.emod_emod]
    apply congrArg (fun q => push tag q v%2); funext t
    by_cases hit : character n t x=s <;> simp [sel,slice,hit,b]
  refine ⟨j,push_div tag lin 8 _ (slice_half 8 g div x s sign),?_,z,?_⟩
  · intro v; rw [modJ]; have hm := mass v
    change push tag b v=2*μ v at hm
    have hv := both v; have bb := bound v; have non := push_nonneg tag _ (nn s) v
    rcases binary v with eq|eq <;> omega
  · rw [modJ,here]; decide

private theorem total_slice_xor {n k} (tag : Cube n → Cube k) (lin : ∀t q,tag (vxor n t q)=vxor k (tag t) (tag q))
    (g : Cube n → Int) (u : Cube n) (sg : Int) (hs : sg=1 ∨ sg= -1)
    (zA : Cube k) (oneA : ∀t,slice n g u sg t%2=1 → tag t=zA)
    (y : Cube k) (s : Int) (hs' : s=1 ∨ s= -1) :
    ∃ x r, (r=1 ∨ r= -1) ∧
      (fun p => slice n g x r p%2) =
      (fun p => if character k (tag p) y = s then slice n g u (-sg) p%2 else 0) := by
  obtain ⟨x,hx⟩ := CapMiddle.pull_character tag lin y
  by_cases hit : character k zA y=s
  · refine ⟨vxor n x u,s*(-sg),by rcases hs with h|h <;> rcases hs' with j|j <;> rw [h,j] <;> decide,?_⟩
    funext t
    have pulled := hx t
    have a := oneA t
    by_cases odd : g t%2=1
    · have yes (h : character n t u=sg) : character n t x=s := by
        rw [pulled,a (by simpa [slice,h] using odd),hit]
      unfold slice
      rw [character_xor]
      rcases character_sign n t x with cx|cx <;> rcases character_sign n t u with cu|cu <;>
        rcases hs with cs|cs <;> rcases hs' with ct|ct <;>
        simp_all [slice]
    · have zero : g t%2=0 := by omega
      unfold slice; split <;> split <;> simp [zero] <;> split <;> simp [zero]
  · refine ⟨x,s,hs',?_⟩
    funext t
    by_cases odd : g t%2=1
    · have yes (h : character n t u=sg) : character n t x≠s := by
        rw [hx t,oneA t (by simpa [slice,h] using odd)]; exact hit
      have pulled := hx t
      rcases character_sign n t x with cx|cx <;> rcases character_sign n t u with cu|cu <;>
        rcases hs with cs|cs <;> rcases hs' with ct|ct <;> simp_all [slice]
    · have zero : g t%2=0 := by omega
      unfold slice; split <;> split <;> simp [zero] <;> split <;> simp [zero]

private def side {k} (μ : Cube k → Int) (y : Cube k) (s : Int) :=
  total k (fun z => if character k z y=s then μ z else 0)

private theorem side_add {k} (μ : Cube k → Int) (y : Cube k) (s) (hs : s=1 ∨ s= -1) :
    side μ y s + side μ y (-s) = total k μ := by
  unfold side; rw [←total_add]; apply congrArg (total k); funext z
  rcases character_sign k z y with h|h <;> rcases hs with e|e <;> simp [h,e]

/-- The projection of the twenty-point half, counted with half of its
even fiber multiplicities, has affine rank at most three. -/
theorem label_bound {n k} (tag : Cube n → Cube k)
    (lin : ∀ t q,tag (vxor n t q)=vxor k (tag t) (tag q))
    (g : Cube n → Int) (div : Divisible 16 g) (u : Cube n) (sg : Int) (hs : sg=1 ∨ sg= -1)
    (zA : Cube k) (oneA : ∀t,slice n g u sg t%2=1 → tag t=zA)
    (μ : Cube k → Int) (nonneg : ∀z,0≤μ z) (weight : total k μ=10)
    (mass : ∀ z,push tag (fun t => slice n g u (-sg) t%2) z = 2*μ z) :
    hRank (foldSupport μ) ≤ 4 := by
  let b := fun t => slice n g u (-sg) t%2
  have size (y : Cube k) (s : Int) (h : s=1 ∨ s= -1) :
      side μ y s = 0 ∨ (4 ≤ side μ y s ∧ side μ y s≠5) := by
    obtain ⟨x,r,hr,eq⟩ := total_slice_xor tag lin g u sg hs zA oneA y s h
    let w := fun z => if character k z y=s then (1:Int) else 0
    have fs := fiber_sum tag b w
    have left (z) : push tag b z * w z = 2 * (if character k z y=s then μ z else 0) := by
      rw [mass]; by_cases e : character k z y=s <;> simp [w,e]
    have right (t) : b t*w (tag t) = if character k (tag t) y=s then b t else 0 := by
      by_cases e : character k (tag t) y=s <;> simp [w,e]
    rw [funext left,funext right,total_mul] at fs
    have cnt : oddWeight (slice n g x r)=2*side μ y s := by
      unfold oddWeight; rw [eq]; exact fs.symm
    have half := slice_half 8 g div x r hr
    have mm := odd_weight_minimum 3 _ half
    have ban := no_ten n _ half
    change _=0 ∨ 8 ≤ _ at mm
    omega
  have sides (y : Cube k) (s : Int) (h : s=1 ∨ s= -1) :
      side μ y s=0 ∨ side μ y s=4 ∨ side μ y s=6 ∨ side μ y s=10 := by
    have l := size y s h
    have r := size y (-s) (by omega)
    have a := side_add μ y s h
    omega
  have far (y : Cube k) (mixed : ∃ p q,μ p≠0 ∧ μ q≠0 ∧ character k p y ≠ character k q y) :
      walsh k μ y=2 ∨ walsh k μ y= -2 := by
    obtain ⟨p,q,hp,hq,ne⟩ := mixed
    have pos (z) (hn : μ z≠0) : 1 ≤ side μ y (character k z y) := by
      rw [←indicator_total z]; apply total_mono; intro v
      by_cases e : v=z
      · subst v; simp [indicatorAt]; have nh := nonneg z; omega
      · simp [indicatorAt,e]; split <;> simp [nonneg]
    have l := pos p hp; have r := pos q hq
    have eq : walsh k μ y=side μ y 1 - side μ y (-1) := by
      rw [walsh_expansion,←total_list]; unfold side
      have sub (m) (f h : Cube m → Int) :
          total m (fun v => f v-h v) = total m f-total m h := by
        induction m with
        | zero => rfl
        | succ m ih => simp only [total,ih]; omega
      rw [←sub]; apply congrArg (total k); funext t
      rcases character_sign k t y with e|e <;> simp [e]
    have a := sides y 1 (.inl rfl)
    have sum := side_add μ y 1 (.inl rfl)
    rcases character_sign k p y with ep|ep <;> rcases character_sign k q y with eq'|eq' <;>
      rw [ep] at l <;> rw [eq'] at r <;> rw [ep,eq'] at ne <;> omega
  rcases WeightTwentyEight.weighted_labels μ nonneg weight far with low|binary
  · exact low
  · apply Classical.byContradiction; intro high
    obtain ⟨j,dj,sub,hit⟩ := label_row tag lin g div u sg hs zA oneA μ binary weight mass
    exact exclude_octad μ j binary weight (by omega) sides dj sub hit

end Walsh64.WeightTwentyEightLabels
