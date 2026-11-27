import Walsh64.CapSixteen
import Walsh64.CapMiddle

namespace Walsh64.CapSixteen

open CapTwelve (Site label liftLabel lifted_flat listed_pair twoPointBucket)
open CapMiddle PlaneRank

abbrev Tag := Bool × Bool × Bool
def tag0 : Tag := (false,false,false)
def tagA : Tag := (false,false,true)
def tagB : Tag := (false,true,false)
def tagC : Tag := (true,false,false)
def tagD : Tag := (true,true,true)

def tagList : List Tag := [tagA,tagA,tagB,tagB,tagC,tagC,tagD,tagD]

def relativeTags {n} (u v w : Cube n) (i j k : Int) (t : Cube n) : Tag :=
  (label u i t,label v j t,label w k t)

private def part {n} (f : Cube n → Int) (tag : Cube n → Tag) (s : Tag) (t : Cube n) :=
  if tag t = s then f t else 0

private def graph {n} (f : Cube n → Int) (tag : Cube n → Tag) (t : Cube (n+3)) :=
  part f tag (t.1,t.2.1,t.2.2.1) t.2.2.2

private theorem graph_flat {n} (f : Cube n → Int) (hf : Flat64 n f) (u v w : Cube n) (i j k : Int)
    (si : i=1 ∨ i= -1) (sj : j=1 ∨ j= -1) (sk : k=1 ∨ k= -1) :
    Flat64 (n+3) (graph f (relativeTags u v w i j k)) := by
  let a := liftLabel f w k
  let b := liftLabel a (false,v) j
  let c := liftLabel b (false,false,u) i
  have h : Flat64 (n+3) c := lifted_flat _ (lifted_flat _ (lifted_flat _ hf _ _ sk) _ _ sj) _ _ si
  have eq : graph f (relativeTags u v w i j k) = c := by
    funext ⟨d,e,g,t⟩
    have step {m} (x : Cube m) (s : Int) (a : Bool) (t : Cube m) :
        label (n:=m+1) (false,x) s (a,t) = label x s t := by simp [label,character]
    have uu : label (n:=n+2) (false,false,u) i (e,g,t) = label u i t := by simp [label,character]
    simp only [graph,part,relativeTags,c,b,a,liftLabel,uu,step]
    generalize label u i t = z
    generalize label v j t = y
    generalize label w k t = x
    cases d <;> cases e <;> cases g <;> cases z <;> cases y <;> cases x <;> rfl
  rw [eq]; exact h

private theorem section_doubles {n} (f : Cube n → Int) (tag : Cube n → Tag) (s : Tag) :
    (foldDoubleSupport (part f tag s)).length = ((foldDoubleSupport f).map tag).countP (fun z => decide (z = s)) := by
  unfold foldDoubleSupport
  generalize cubeList n = xs
  induction xs with
  | nil => rfl
  | cons t xs ih =>
    by_cases ht : tag t = s <;> by_cases hd : f t = 2 ∨ f t = -2 <;>
      simp [part,ht,hd,List.countP_cons,List.filter_cons] at ih ⊢ <;> exact ih

private theorem from_tags {n} (f : Cube n → Int) (hf : Flat64 n f)
    (values : ∀ t, signedOrZero (f t) ∨ doubled (f t))
    (u v w : Cube n) (i j k : Int) (si : i=1 ∨ i= -1) (sj : j=1 ∨ j= -1) (sk : k=1 ∨ k= -1)
    (odd : ∀ t, f t % 2 = 1 → relativeTags u v w i j k t = tag0)
    (perm : ((foldDoubleSupport f).map (relativeTags u v w i j k)).Perm tagList) :
    ∃ inner : Cube n → Int, (foldSupport inner = foldOddSupport f) ∧
      (∀ t, signedOrZero (inner t)) ∧
      ∃ p q r s a b c d : Site n, p.point ≠ q.point ∧
        Flat64 _ (bucketRow inner (twoPointBucket p q) (twoPointBucket r s)
          (twoPointBucket a b) (twoPointBucket c d)) := by
  let tag := relativeTags u v w i j k
  have lengths (s : Tag) : (foldDoubleSupport (part f tag s)).length = tagList.countP (fun z => decide (z = s)) := by
    rw [section_doubles]; exact perm.countP_eq _
  have absent (s : Tag) (zero : tagList.countP (fun z => decide (z = s)) = 0) (x) (hx : doubled (f x)) : tag x ≠ s := by
    intro eq
    have mem : s ∈ tagList := perm.mem_iff.mp (List.mem_map.mpr ⟨x,(mem_foldDoubleSupport _ _).2 hx,eq⟩)
    have pos : 0 < tagList.countP (fun z => decide (z = s)) := List.countP_pos_iff.mpr ⟨s,mem,by simp⟩; omega
  have shapes (s : Tag) (off : s ≠ tag0) (v) : part f tag s v = 0 ∨ doubled (part f tag s v) := by
    by_cases eq : tag v = s
    · simp only [part,if_pos eq]
      rcases values v with (h|h|h)|d
      · exact .inl h
      · exact (off (eq.symm.trans (odd v (by rw [h]; decide)))).elim
      · exact (off (eq.symm.trans (odd v (by rw [h]; decide)))).elim
      · exact .inr d
    · simp [part,eq]
  have pair (s : Tag) (off : s ≠ tag0) (two : tagList.countP (fun z => decide (z = s)) = 2) :
      ∃ p q : Site n, p.point ≠ q.point ∧ part f tag s = twoPointBucket p q := by
    apply listed_pair _ (shapes s off)
    rw [← doubles_length,lengths,two]; rfl
  have zeroPart (s : Tag) (off : s ≠ tag0) (zero : tagList.countP (fun z => decide (z = s)) = 0) (v) : part f tag s v = 0 := by
    rcases shapes s off v with a|b
    · exact a
    · by_cases eq : tag v = s
      · have db : doubled (f v) := by simpa [part,eq] using b
        exact (absent s zero v db eq).elim
      · simp [part,eq]
  have unit (v) : signedOrZero (part f tag tag0 v) := by
    rcases values v with a|b
    · by_cases eq : tag v = tag0 <;> simp [part,eq,signedOrZero] at * <;> assumption
    · simp [part,absent tag0 (by decide) v b,signedOrZero]
  have support : foldSupport (part f tag tag0) = foldOddSupport f := by
    unfold foldSupport foldOddSupport
    apply List.filter_congr; intro x _
    rcases values x with (h|h|h)|b
    · simp [part,h]
    · have same := odd x (by rw [h]; decide)
      simp [part,tag,same,h]
    · have same := odd x (by rw [h]; decide)
      simp [part,tag,same,h]
    · have miss := absent tag0 (by decide) x b
      rcases b with h|h <;> simp [part,miss,h]
  obtain ⟨p,q,pq,eqA⟩ := pair tagA (by decide) (by decide)
  obtain ⟨r,s,_,eqB⟩ := pair tagB (by decide) (by decide)
  obtain ⟨a,b,_,eqC⟩ := pair tagC (by decide) (by decide)
  obtain ⟨c,d,_,eqD⟩ := pair tagD (by decide) (by decide)
  refine ⟨part f tag tag0,support,unit,p,q,r,s,a,b,c,d,pq,?_⟩
  have eq : graph f tag = bucketRow (part f tag tag0) (twoPointBucket p q) (twoPointBucket r s)
      (twoPointBucket a b) (twoPointBucket c d) := by
    funext ⟨i,j,k,x⟩; cases i <;> cases j <;> cases k <;>
      first | rfl | exact congrFun eqA x | exact congrFun eqB x | exact congrFun eqC x |
        exact congrFun eqD x | exact zeroPart _ (by dsimp; decide) (by dsimp; decide) x
  rw [←eq]; exact graph_flat f hf u v w i j k si sj sk

private theorem pulled_tag {n k} (q : Cube (n+1) → Cube k)
    (lin : ∀ t w, q (vxor _ t w) = vxor _ (q t) (q w)) (y : Cube k) :
    ∃ u : Cube n, ∃ i : Int, (i=1 ∨ i= -1) ∧
      ∀ t, label u i t = decide (character k (q (lift t)) y = -1) := by
  obtain ⟨⟨b,u⟩,h⟩ := pull_character q lin y
  refine ⟨u,if b then -1 else 1,by cases b <;> simp,?_⟩
  intro t; rw [←h (lift t)]
  cases b <;> rcases character_sign n t u with e|e <;> simp [label,lift,character,e]

/-- With eight doubles, outside rank three forces the 32 odd points into
homogeneous rank at most eight via the graph of three quotient characters. -/
theorem eight_double_rank {n} (f : Cube n → Int) (flat : Flat64 n f)
    (values : ∀ t, signedOrZero (f t) ∨ doubled (f t)) (odd : ∃ t, f t % 2 = 1)
    (eight : (foldDoubleSupport f).length = 8)
    (high : 3 ≤ outerRank (foldOddSupport f) (foldDoubleSupport f)) :
    hRank (foldOddSupport f) ≤ 8 := by
  let U := (foldOddSupport f).map lift
  let q := SpanQuotient.proj U
  have lin := SpanQuotient.linear U
  have val : ∀ t, signedOrZero (liftRow f t) ∨ doubled (liftRow f t) := by
    rintro ⟨b,t⟩; cases b
    · exact .inl (.inl rfl)
    · exact values t
  have z (v) (h : liftRow f v % 2 = 1) : q v = origin _ := by
    apply (SpanQuotient.kernel U v).2
    obtain ⟨b,t⟩ := v; cases b
    · simp [liftRow] at h
    · exact .point (List.mem_map.mpr ⟨t,(mem_foldOddSupport f t).2 h,rfl⟩)
  obtain ⟨t,ht⟩ := odd
  have lf := liftRow_flat flat
  obtain ⟨x,y,w,perm⟩ := four_pair_tags q (foldDoubleSupport (liftRow f))
    (by rw [liftRow_doubles,List.length_map,eight])
    (folded_outer_even lf val q lin z ⟨(true,t),ht⟩)
    (fun d => by have h := folded_outer_cut lf val q lin z d; dsimp only at h; omega)
    (by rw [liftRow_doubles]; exact high)
  obtain ⟨u,i,si,hu⟩ := pulled_tag q lin x
  obtain ⟨v,j,sj,hv⟩ := pulled_tag q lin y
  obtain ⟨s,k,sk,hs⟩ := pulled_tag q lin w
  have ident (t : Cube n) : relativeTags u v s i j k t =
      (decide (character _ (q (lift t)) x = -1),decide (character _ (q (lift t)) y = -1),
       decide (character _ (q (lift t)) w = -1)) := by simp [relativeTags,hu,hv,hs]
  have zeros (t : Cube n) (h : f t % 2 = 1) : relativeTags u v s i j k t = tag0 := by
    rw [ident,show q (lift t) = origin _ from z (true,t) h]; simp [tag0,char_zero]
  have tagPerm : ((foldDoubleSupport f).map (relativeTags u v s i j k)).Perm tagList := by
    rw [liftRow_doubles,List.map_map] at perm
    simpa only [Function.comp_def,←funext ident] using perm
  obtain ⟨inner,eq,single,p,r,a,b,c,d,e,g,distinct,ff⟩ :=
    from_tags f flat values u v s i j k si sj sk zeros tagPerm
  rw [←eq]; exact four_bucket_hRank _ _ _ _ _ _ _ _ _ distinct single ff

/-- The direction-level sixteen-pair case uses only the published
weight-32 cubic-orthogonal affine rank bound nine. -/
theorem direction_ne_sixteen (cat : CubicRankBound 32 10)
    (a : Cube 15 → Int) (ha : CubeWitness 15 a) (d : Cube 15) (hd : d ≠ origin 15) :
    pairSum 15 (fun p => atMag 1 (a p)) d ≠ 16 := by
  intro pairCount
  obtain ⟨f,rows⟩ := CapTen.direction_rows (n:=14) a ha d hd 16 pairCount
  have odd := odd_of_weight rows (by decide)
  have oddAt (b) : ∃ t, f b t % 2 = 1 := by
    obtain ⟨t,h⟩ := odd; exact ⟨t,by rwa [rows.common]⟩
  have eight (b) : (foldDoubleSupport (f b)).length = 8 := by
    have h := rows.doubles b; rw [←doubles_length] at h; omega
  let E := foldOddSupport (f false)
  let r := fun b => outerRank E (foldDoubleSupport (f b))
  have limit (b) : r b ≤ 3 := by
    have budget := row_outer_budget (rows.flat b) (rows.values b) (oddAt b)
    rw [common_odd_list rows b,eight] at budget
    change outerRank (foldOddSupport (f false)) (foldDoubleSupport (f b)) ≤ 3; omega
  have extreme (b) (big : 3 ≤ r b) : hRank E ≤ 8 := by
    have same := common_odd_list rows b
    have bound := eight_double_rank (f b) (rows.flat b) (rows.values b) (oddAt b) (eight b)
      (by rw [same]; exact big)
    rw [same] at bound; exact bound
  let s := fun t => f false t % 2
  have one (t) : s t = 0 ∨ s t = 1 := by dsimp [s]; omega
  have low := cat s one (CapTen.flat_odd_moments14 _ (rows.flat false)) rows.weight
  have same : foldOddSupport s = E := by simp [E,foldOddSupport,s]
  rw [same] at low
  have dims : 15 ≤ hRank E + r false + r true := joint_rank_bound rows odd
  have r0 := limit false; have r1 := limit true
  by_cases h : 3 ≤ r false
  · have := extreme false h; omega
  · by_cases h : 3 ≤ r true
    · have := extreme true h; omega
    · omega

end Walsh64.CapSixteen