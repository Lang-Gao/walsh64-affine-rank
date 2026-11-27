import Walsh64.ReviewedReduction

namespace Walsh64.PlaneCoordinates

private theorem symChar (n) (v x : Cube n) : character n v x = character n x v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a,v⟩ := v; obtain ⟨b,x⟩ := x
    cases a <;> cases b <;> simp [character,ih v x]

theorem charSum (n) (p q x : Cube n) :
    character n (vxor n p q) x = character n p x * character n q x := by
  rw [symChar,character_xor,symChar n x p,symChar n x q]

private theorem charEq (n) {u v : Cube n} (h : ∀ x, character n u x = character n v x) : u = v := by
  apply Classical.byContradiction; intro neq
  obtain ⟨x,hx⟩ := separates n u v neq
  exact hx (h x)

private theorem originChar (n) (t : Cube n) : character n (origin n) t = 1 := by
  rw [symChar,char_at_origin]

theorem xor0 (n) (t : Cube n) : vxor n t (origin n) = t := by
  induction n with
  | zero => cases t; rfl
  | succ n ih => obtain ⟨b,t⟩ := t; simp [vxor,origin,ih]

theorem xorC (n) (u v : Cube n) : vxor n u v = vxor n v u := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a,u⟩ := u; obtain ⟨b,v⟩ := v
    cases a <;> cases b <;> simp [vxor,ih u v]

theorem xorA (n) (u v w : Cube n) :
    vxor n (vxor n u v) w = vxor n u (vxor n v w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a,u⟩ := u; obtain ⟨b,v⟩ := v; obtain ⟨c,w⟩ := w
    cases a <;> cases b <;> cases c <;> simp [vxor,ih]

private theorem permSubset {α : Type} [DecidableEq α] (xs ys : List α)
    (nd : xs.Nodup) (len : xs.length = ys.length) (sub : ∀ t ∈ xs, t ∈ ys) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons a xs ih =>
    have ha := sub a (by simp)
    obtain ⟨hna,hnx⟩ := List.nodup_cons.mp nd
    apply (List.Perm.cons a (ih (ys.erase a) hnx ?_ ?_)).trans (List.perm_cons_erase ha).symm
    · have := List.length_erase_of_mem ha
      simp only [List.length_cons] at len; omega
    · intro t ht
      have h : t ≠ a := fun e => hna (e ▸ ht)
      simpa [h,Ne.symm h] using sub t (by simp [ht])

theorem cubePerm {n} (f : Cube n → Cube n) (hi : ∀ x y, f x = f y → x = y) :
    ((cubeList n).map f).Perm (cubeList n) := by
  apply permSubset _ _ _ (List.length_map _) (fun t _ => cube_mem _ t)
  have aux (xs : List (Cube n)) (nd : xs.Nodup) : (xs.map f).Nodup := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      obtain ⟨h,nd⟩ := List.nodup_cons.mp nd
      apply List.nodup_cons.mpr
      refine ⟨?_,ih nd⟩
      intro e; obtain ⟨t,ht,eq⟩ := List.mem_map.mp e; exact h (hi t a eq ▸ ht)
  exact aux _ (cube_nodup _)

/-- A pair of mutually contragredient linear coordinate changes, specified
solely by preservation of the character pairing. -/
private structure Frame (n : Nat) where
  pos : Cube n → Cube n
  dual : Cube n → Cube n
  law : ∀ v x, character n (pos v) (dual x) = character n v x

private def Frame.transpose {n} (f : Frame n) : Frame n where
  pos := f.dual
  dual := f.pos
  law := fun t x => by rw [symChar,f.law,symChar]

private theorem Frame.inj {n} (f : Frame n) (x y) (eq : f.pos x = f.pos y) : x = y :=
  charEq n (fun t => by rw [← f.law x t,eq,f.law])

private theorem Frame.onto {n} (f : Frame n) (z) : ∃ x, f.pos x = z := by
  obtain ⟨u,_,e⟩ := List.mem_map.mp ((cubePerm _ f.inj).symm.mem_iff.mp (cube_mem n z))
  exact ⟨u,e⟩

private theorem Frame.zero {n} (f : Frame n) : f.pos (origin n) = origin n := by
  apply charEq n; intro z
  obtain ⟨x,eq⟩ := f.transpose.onto z
  change f.dual x = z at eq; subst z; rw [f.law,originChar,originChar]

private theorem Frame.add {n} (f : Frame n) (u v) :
    f.pos (vxor n u v) = vxor n (f.pos u) (f.pos v) := by
  apply charEq n; intro z
  obtain ⟨x,eq⟩ := f.transpose.onto z
  change f.dual x = z at eq; subst z
  rw [f.law,charSum,charSum,f.law,f.law]

private def Frame.comp {n} (f g : Frame n) : Frame n where
  pos := fun t => f.pos (g.pos t)
  dual := fun x => f.dual (g.dual x)
  law := fun t x => by rw [f.law,g.law]

private def Frame.lift {n} (f : Frame n) : Frame (n+1) where
  pos := fun (b,x) => (b,f.pos x)
  dual := fun (b,x) => (b,f.dual x)
  law := by intro ⟨b,t⟩ ⟨a,x⟩; simp [character,f.law]

private def axisFrame {n} (d : Cube (n+1)) (hd : d ≠ origin _) : Frame (n+1) where
  pos := (chooseAxis n d hd).pos
  dual := (chooseAxis n d hd).dual
  law := fun t x => by simpa [Axis.coordinates] using ((chooseAxis n d hd).coordinates.law t x).symm

private theorem axisHead {n} (d : Cube (n+1)) (hd : d ≠ origin _) :
    (axisFrame d hd).pos (headDir n) = d := frame_head _

private def Frame.shift {n} (f : Frame n) (v : Cube n) : Coordinates n where
  position := fun x => vxor n v (f.pos x)
  dual := f.dual
  phase := fun x => character n v (f.dual x)
  isSign := fun x => character_sign _ _ _
  perm := cubePerm _ (fun x y h => f.inj _ _ (by simpa only [xor_twice] using congrArg (vxor n v) h))
  law := by
    intro t x; rw [charSum,f.law]
    rcases character_sign n v (f.dual x) with h|h <;> simp [h]

private theorem Frame.shiftOnto {n} (f : Frame n) (v z : Cube n) :
    ∃ t, (f.shift v).position t = z := by
  obtain ⟨t,h⟩ := f.onto (vxor n v z)
  exact ⟨t,by simp [Frame.shift,h,xor_twice]⟩

private theorem charHead (n) (b : Bool) (t : Cube n) :
    character (n+1) (b,t) (headDir n) = if b then -1 else 1 := by
  cases b <;> simp [headDir,character,char_at_origin]

private theorem shiftPair (n) (p v x y : Cube n) (eq : vxor n p v = vxor n x y) :
    vxor n (vxor n p v) x = y := by
  rw [eq,xorC n (vxor n x y) x,xor_twice]

/-- Extend the two independent directions of an affine plane to a coordinate
frame. The second generator can carry a component on the first generator. -/
private theorem parameterize {n} (p q r s : Cube (n+2))
    (nd : [p,q,r,s].Nodup) (eq : vxor _ p q = vxor _ r s) :
    ∃ f : Frame (n+2), ∀ b c (t : Cube n),
      (vxor _ p (f.pos (b,c,t)) ∈ [p,q,r,s]) ↔ t = origin n := by
  have pq : p ≠ q := by intro h; subst q; simp at nd
  have pr : p ≠ r := by intro h; subst r; simp at nd
  have qr : q ≠ r := by intro h; subst r; simp at nd
  let d := vxor (n+2) p q
  have hd : d ≠ origin _ := fun h => pq ((xor_origin_iff _ _ _).mp h)
  let k := axisFrame d hd
  have kd : k.pos (headDir (n+1)) = d := axisHead _ _
  obtain ⟨⟨e,w⟩,hw⟩ := k.onto (vxor _ p r)
  have hn : w ≠ origin (n+1) := by
    intro z; subst w; cases e with
    | false =>
      change k.pos (origin (n+2)) = vxor _ p r at hw
      rw [k.zero] at hw; exact pr ((xor_origin_iff _ _ _).mp hw.symm)
    | true =>
      change k.pos (headDir (n+1)) = vxor _ p r at hw
      rw [kd] at hw
      exact qr (by simpa only [d,xor_twice] using congrArg (vxor (n+2) p) hw)
  let j := axisFrame w hn
  let f := k.comp j.lift
  let chart := fun t => vxor (n+2) p (f.pos t)
  have inj (u v) (h : chart u = chart v) : u = v :=
    f.inj _ _ (by simpa only [chart,xor_twice] using congrArg (vxor (n+2) p) h)
  have zero : chart (false,false,origin n) = p := by
    change vxor (n+2) p (f.pos (origin (n+2))) = p
    rw [f.zero,xor0]
  have b10 : f.pos (true,false,origin n) = d := by
    change k.pos (true,j.pos (origin (n+1))) = d; rw [j.zero]; exact kd
  have first : chart (true,false,origin n) = q := by simp only [chart,b10,d,xor_twice]
  have second : chart (e,true,origin n) = r := by
    change vxor _ p (k.pos (e,j.pos (headDir n))) = r
    rw [show j.pos (headDir n) = w from axisHead _ _,hw,xor_twice]
  have fourth : chart (!e,true,origin n) = s := by
    have toggle : vxor (n+2) (true,false,origin n) (e,true,origin n) = (!e,true,origin n) := by
      have h0 := (xor_origin_iff n (origin n) (origin n)).mpr rfl
      cases e <;> simp [vxor,h0]
    rw [← toggle]
    change vxor _ p (f.pos (vxor _ _ _)) = s
    rw [f.add,b10,← xorA,xorC _ p d,xorA]
    change vxor _ d (chart (e,true,origin n)) = s
    rw [second]; exact shiftPair _ p q r s eq
  refine ⟨f,?_⟩; intro b c t
  change chart (b,c,t) ∈ _ ↔ _
  constructor
  · intro h
    simp only [List.mem_cons,List.mem_nil_iff,or_false,← zero,← first,← second,← fourth] at h
    rcases h with h|h|h|h
    all_goals exact congrArg (fun (z : Cube (n+2)) => z.2.2) (inj _ _ h)
  · rintro rfl
    cases e <;> cases b <;> cases c <;> simp_all


private theorem characterFlat {n} (c : Coordinates n) (i : Cube n → Int) (flat : Flat64 n i) :
    Flat64 n (fun x => i (c.position x)) := by
  intro x; rw [walsh_reindex]
  rcases c.isSign x with h|h <;> simpa [h,Int.mul_neg,Int.neg_mul] using flat (c.dual x)

private theorem signSolve (A B K : Int) (sa : A = 1 ∨ A = -1) (hh : K = A*B) : B=A*K := by
  rcases sa with rfl|rfl <;> simp_all

/-- Adapt the three frequency axes to one odd hyperplane and its outside
plane. The last condition transports its exact affine dimension, using
uniqueness of the nonzero normal. -/
theorem chart_four {n} {a i : Cube (n+3) → Int}
    (flat : Flat64 (n+3) i) (values : ∀ t, signedOrZero (i t) ∨ doubled (i t))
    (sameOdd : ∀ t, a t % 2 = i t % 2) (oddPoint : ∃ t, a t % 2 ≠ 0)
    (u : OddNormal a) (hu : u.axis ≠ origin _)
    (off : ∀ t, atMag 2 (i t) = 1 → character _ t u.axis ≠ u.sign)
    (pts : ∃ p q r s : Cube (n+3),
      (cubeList _).filter (fun t => decide (atMag 2 (i t) = 1)) = [p,q,r,s] ∧
      [p,q,r,s].Nodup ∧ vxor _ p q = vxor _ r s) :
    ∃ c : Coordinates (n+3),
      Flat64 (n+3) (fun x => i (c.position x)) ∧
      (∀ v : Cube (n+2), signedOrZero (i (c.position (false,v)))) ∧
      (∀ b d (t : Cube n), if t = origin n then doubled (i (c.position (true,b,d,t)))
        else i (c.position (true,b,d,t)) = 0) ∧
      (∀ x, c.dual x = origin _ → x = origin _) ∧
      ((∀ v : OddNormal a, v.axis ≠ origin _ → v.axis = u.axis) →
        FullAffine (n+2) (fun v => i (c.position (false,v)))) := by
  let nf := (axisFrame u.axis hu).transpose
  have ndual : nf.dual (headDir (n+2)) = u.axis := axisHead _ _
  have dotHead (b : Bool) (v : Cube (n+2)) :
      character _ (nf.pos (b,v)) u.axis = (if b then -1 else 1) := by
    rw [← ndual,nf.law,charHead]
  let ob := decide (u.sign = 1)
  have side (b : Bool) (v : Cube (n+2)) :
      character _ (nf.pos (b,v)) u.axis = u.sign ↔ b ≠ ob := by
    rw [dotHead]; rcases u.isSign with h|h <;> cases b <;> simp [ob,h]
  obtain ⟨p,q,r,s,points,nd,plane⟩ := pts
  have member (x) : atMag 2 (i x) = 1 ↔ x ∈ [p,q,r,s] := by
    rw [← points]; simp [cube_mem]
  obtain ⟨⟨bp,p₀⟩,hp⟩ := nf.onto p; subst p
  obtain ⟨⟨bq,q₀⟩,hq⟩ := nf.onto q; subst q
  obtain ⟨⟨br,r₀⟩,hr⟩ := nf.onto r; subst r
  obtain ⟨⟨bs,s₀⟩,hs⟩ := nf.onto s; subst s
  have tagged (b : Bool) (v : Cube (n+2)) (hit : atMag 2 (i (nf.pos (b,v))) = 1) : b = ob := by
    by_cases h : b = ob
    · exact h
    · exact (off _ hit ((side b v).mpr h)).elim
  have ep := tagged bp p₀ ((member _).mpr (by simp))
  have eq := tagged bq q₀ ((member _).mpr (by simp))
  have er := tagged br r₀ ((member _).mpr (by simp))
  have es := tagged bs s₀ ((member _).mpr (by simp))
  subst bp; subst bq; subst br; subst bs
  have distinct : [p₀,q₀,r₀,s₀].Nodup := by
    simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.mem_nil_iff,or_false,not_false_eq_true,
      true_and,and_true,not_or] at nd ⊢
    exact ⟨⟨fun h => nd.1.1 (h ▸ rfl), fun h => nd.1.2.1 (h ▸ rfl),
      fun h => nd.1.2.2 (h ▸ rfl)⟩, ⟨fun h => nd.2.1.1 (h ▸ rfl),
      fun h => nd.2.1.2 (h ▸ rfl)⟩,fun h => nd.2.2 (h ▸ rfl)⟩
  rw [← nf.add,← nf.add] at plane
  have epq := nf.inj _ _ plane
  obtain ⟨pf,param⟩ := parameterize p₀ q₀ r₀ s₀ distinct (congrArg Prod.snd epq)
  let f := nf.comp pf.lift
  let offset := nf.pos (!ob,p₀)
  let c := f.shift offset
  have coord (b : Bool) (v : Cube (n+2)) :
      c.position (b,v) = nf.pos (if b then ob else !ob,vxor _ p₀ (pf.pos v)) := by
    change vxor _ (nf.pos (!ob,p₀)) (nf.pos (b,pf.pos v)) = _
    rw [← nf.add]; cases b <;> cases ob <;> rfl
  have tag (b : Bool) (v : Cube (n+2)) :
      character _ (c.position (b,v)) u.axis = u.sign ↔ b = false := by
    rw [coord,side]; cases b <;> cases ob <;> decide
  have rawMem (z : Cube (n+2)) :
      atMag 2 (i (nf.pos (ob,z))) = 1 ↔ z ∈ [p₀,q₀,r₀,s₀] := by
    rw [member]
    have inj (v w : Cube (n+2)) : nf.pos (ob,v) = nf.pos (ob,w) ↔ v=w :=
      ⟨fun h => congrArg Prod.snd (nf.inj _ _ h), fun h => h ▸ rfl⟩
    simp [inj]
  have outside (b d : Bool) (t : Cube n) : atMag 2 (i (c.position (true,b,d,t))) = 1 ↔
      t = origin n := by rw [coord]; exact (rawMem _).trans (param _ _ _)
  have oddTag (b : Bool) (v : Cube (n+2)) (h : a (c.position (b,v)) % 2 ≠ 0) : b = false :=
    (tag b v).mp (u.constant _ h)
  have atDouble (z : Int) : atMag 2 z = 1 ↔ doubled z := by
    unfold atMag doubled
    split <;> rename_i h
    · exact ⟨fun _ => h, fun _ => rfl⟩
    · exact ⟨fun t => by contradiction, fun t => (h t).elim⟩
  refine ⟨c,characterFlat _ _ flat,?_,?_,?_,?_⟩
  · intro v
    rcases values (c.position (false,v)) with h|h
    · exact h
    · have hit : atMag 2 (i (c.position (false,v))) = 1 := (atDouble _).mpr h
      exact (off _ hit ((tag false v).mpr rfl)).elim
  · intro b d t; split
    · rename_i h; exact (atDouble _).mp ((outside b d t).mpr h)
    · rename_i h
      have no := fun hp => h ((outside b d t).mp hp)
      have ev : i (c.position (true,b,d,t)) % 2 = 0 := by
        apply Classical.byContradiction; intro hodd
        exact Bool.noConfusion (oddTag true _ (by rwa [sameOdd]))
      rcases values (c.position (true,b,d,t)) with (z|z|z)|(z|z) <;>
        simp [atMag,z] at ev no ⊢
  · intro x hx
    exact f.transpose.inj _ _ (hx.trans f.transpose.zero.symm)
  · intro onlyNormal y k constant
    obtain ⟨w,hw⟩ := oddPoint
    obtain ⟨⟨b,v⟩,he⟩ := f.shiftOnto offset w
    change c.position (b,v) = w at he; subst w
    have hb := oddTag _ _ hw; subst b
    have hnon : i (c.position (false,v)) ≠ 0 := by rw [sameOdd] at hw; omega
    have value := constant v hnon
    have ks := character_sign (n+2) v y; rw [value] at ks
    let z : Cube (n+3) := (false,y)
    have zs : (c.phase z)*k = 1 ∨ (c.phase z)*k = -1 := by
      rcases c.isSign z with h|h <;> rcases ks with hk|hk <;> simp [h,hk]
    let normal : OddNormal a := {
      axis := c.dual z, sign := (c.phase z)*k, isSign := zs,
      constant := by
        intro w hw
        obtain ⟨⟨b,t⟩,e⟩ := f.shiftOnto offset w
        change c.position (b,t) = w at e; subst w
        have e := oddTag _ _ hw; subst b
        have hnon : i (c.position (false,t)) ≠ 0 := by rw [sameOdd] at hw; omega
        have h := c.law (false,t) z
        have eqk : character (n+3) (false,t) z = k := constant t hnon
        rw [eqk] at h
        exact signSolve _ _ _ (c.isSign z) h }
    have cz : c.dual (origin (n+3)) = origin _ := f.transpose.zero
    have ch : c.dual (headDir (n+2)) = u.axis := by
      change nf.dual (true,pf.dual (origin (n+2))) = _
      rw [show pf.dual (origin _) = origin _ from pf.transpose.zero]; exact ndual
    by_cases zero : normal.axis = origin (n+3)
    · have ez : c.dual z = c.dual (origin _) := zero.trans cz.symm
      exact congrArg Prod.snd (f.transpose.inj _ _ ez)
    · have ez : c.dual z = c.dual (headDir _) := (onlyNormal normal zero).trans ch.symm
      exact False.elim (Bool.noConfusion (congrArg Prod.fst (f.transpose.inj _ _ ez)))

theorem plane_chart {n} {a i : Cube (n+3) → Int} (rows : BranchPair (n+3) a i)
    (weight : countMag (n+3) 1 a = 48) (u : OddNormal a) (hu : u.axis ≠ origin _)
    (onlyNormal : ∀ v : OddNormal a, v.axis ≠ origin _ → v.axis = u.axis) :
    ∃ c : Coordinates (n+3),
      Flat64 (n+3) (fun x => i (c.position x)) ∧
      (∀ v : Cube (n+2), signedOrZero (i (c.position (false,v)))) ∧
      (∀ b d (t : Cube n), if t = origin n then doubled (i (c.position (true,b,d,t)))
        else i (c.position (true,b,d,t)) = 0) ∧
      FullAffine (n+2) (fun v => i (c.position (false,v))) := by
  obtain ⟨p,q,r,s,pts,nd,pl,_⟩ := four_outside_plane rows weight u hu
  obtain ⟨c,flat,single,outside,_,full⟩ := chart_four rows.inactiveFlat rows.inactiveValues
    rows.sameOdd (odd_position rows) u hu (four_doubles_outside rows weight u hu)
    ⟨p,q,r,s,pts,nd,pl⟩
  exact ⟨c,flat,single,outside,full onlyNormal⟩

private def corner (p q r s : Int) (b d : Bool) : Int :=
  if b then (if d then s else r) else (if d then q else p)

private def phaseBit (b : Bool) : Int := if b then -1 else 1

private theorem four_signs (p q r s : Int) (hp : doubled p) (hq : doubled q)
    (hr : doubled r) (hs : doubled s) (balanced : (p+q+r+s)%8 = 0) :
    ∃ a b c : Bool, ∀ j k : Bool,
      corner p q r s j k * (phaseBit a * phaseBit (j && b) * phaseBit (k && c)) = 2 := by
  rcases hp with rfl|rfl <;> rcases hq with rfl|rfl <;> rcases hr with rfl|rfl <;>
    rcases hs with rfl|rfl <;> revert balanced <;> decide

/-- A modulation on the three selected axes makes all outside signs positive.
The Walsh sign shift does not change the inner support. -/
theorem normalizeSigns {n} (g : Cube (n+3) → Int) (flat : Flat64 (n+3) g)
    (inner : ∀ v : Cube (n+2), signedOrZero (g (false,v)))
    (outer : ∀ b c (t : Cube n), if t = origin n then doubled (g (true,b,c,t))
      else g (true,b,c,t) = 0)
    :
    ∃ z : Cube (n+3),
      let f := fun v => g v * character (n+3) v z
      Flat64 (n+3) f ∧ (∀ v : Cube (n+2), signedOrZero (f (false,v))) ∧
      (∀ b c (t : Cube n), f (true,b,c,t) = (if t = origin n then 2 else 0)) ∧
      (FullAffine (n+2) (fun v => g (false,v)) →
        FullAffine (n+2) (fun v => f (false,v))) := by
  let v := fun (b c : Bool) => g (true,b,c,origin n)
  have sign (b c) : doubled (v b c) := by simpa [v] using outer b c (origin n)
  have wk (b c) : walsh n (fun t => g (true,b,c,t)) (origin n) = v b c := by
    have he (t : Cube n) : g (true,b,c,t) = spike n (v b c) t := by
      by_cases h : t = origin n
      · subst t; rw [spike_origin]
      · rw [spike_off n _ _ h]; simpa [h] using outer b c t
    rw [show (fun t => g (true,b,c,t)) = _ from funext he,walsh_spike]
  let innerW := walsh (n+2) (fun t => g (false,t)) (origin (n+2))
  let outerW := walsh (n+2) (fun t => g (true,t)) (origin (n+2))
  have plus := signs_of_square _ (flat (false,origin (n+2)))
  have minus := signs_of_square _ (flat (true,origin (n+2)))
  change innerW + outerW = 8 ∨ innerW + outerW = -8 at plus
  change innerW - outerW = 8 ∨ innerW - outerW = -8 at minus
  have value : outerW = (v false false + v false true) + (v true false + v true true) := by
    change (walsh n _ (origin n) + walsh n _ (origin n)) +
        (walsh n _ (origin n) + walsh n _ (origin n)) = _
    rw [wk false false,wk false true,wk true false,wk true true]
  obtain ⟨a,b,c,ph⟩ := four_signs _ _ _ _ (sign false false) (sign false true)
    (sign true false) (sign true true) (by omega)
  let z : Cube (n+3) := (a,b,c,origin n)
  have cf (j k) (t : Cube n) : character (n+3) (true,j,k,t) z =
      phaseBit a * phaseBit (j && b) * phaseBit (k && c) := by
    cases a <;> cases b <;> cases c <;> cases j <;> cases k <;>
      simp [z,phaseBit,character,char_at_origin]
  refine ⟨z,?_,?_,?_,?_⟩
  · intro x; rw [modulate]; exact flat _
  · intro t
    rcases inner t with h|h|h <;> rcases character_sign (n+3) (false,t) z with k|k <;>
      simp [h,k,signedOrZero]
  · intro j k t
    change g (true,j,k,t) * character (n+3) (true,j,k,t) z = _
    by_cases ht : t = origin n
    · subst t
      rw [if_pos rfl,cf]
      have cg : corner (v false false) (v false true) (v true false) (v true true) j k = v j k := by
        cases j <;> cases k <;> rfl
      simpa only [cg] using ph j k
    · have h : g (true,j,k,t) = 0 := by simpa [ht] using outer j k t
      simp [h,ht]
  · intro full y k hk
    apply full y k; intro t ht
    apply hk t
    rcases character_sign (n+3) (false,t) z with e|e <;> simpa [e] using ht

/-- The normalized inactive row is an affine reindexing of the original
followed by one Walsh modulation. Its inner row has full affine span. -/
theorem normalized_inactive {n} {a i : Cube (n+3) → Int} (rows : BranchPair (n+3) a i)
    (weight : countMag (n+3) 1 a = 48) (u : OddNormal a) (hu : u.axis ≠ origin _)
    (onlyNormal : ∀ v : OddNormal a, v.axis ≠ origin _ → v.axis = u.axis) :
    ∃ (c : Coordinates (n+3)) (z : Cube (n+3)),
      let f := fun t => i (c.position t) * character (n+3) t z
      Flat64 (n+3) f ∧ (∀ v : Cube (n+2), signedOrZero (f (false,v))) ∧
      (∀ b d (t : Cube n), f (true,b,d,t) = (if t = origin n then 2 else 0)) ∧
      FullAffine (n+2) (fun v => f (false,v)) := by
  obtain ⟨c,h,inner,outer,full⟩ := plane_chart rows weight u hu onlyNormal
  obtain ⟨z,flat,single,outside,hfull⟩ := normalizeSigns (fun t => i (c.position t)) h inner outer
  exact ⟨c,z,flat,single,outside,hfull full⟩

end Walsh64.PlaneCoordinates
