import Walsh64.GaussianRow

namespace Walsh64.Period

private theorem point_le_total {n} (f : Cube n → Int) (nonneg : ∀ x, 0 ≤ f x) (p : Cube n) :
    f p ≤ total n f := by
  have h := total_mono n (fun t => indicatorAt p t * f p) f (by
    intro t; by_cases e : t = p <;> simp [indicatorAt,e,nonneg])
  have mult : (fun t => indicatorAt p t * f p) = (fun t => f p * indicatorAt p t) :=
    funext fun _ => Int.mul_comm _ _
  rw [mult,total_mul,indicator_total,Int.mul_one] at h
  exact h

private theorem walsh_twice (n) (f : Cube n → Int) (x) :
    walsh n (fun t => 2*f t) x = 2*walsh n f x := by
  induction n with
  | zero => rfl
  | succ n ih => obtain ⟨b,x⟩ := x; cases b <;> simp [walsh,ih,Int.mul_add,Int.mul_sub]

/-- A direction with 32 pairs produces two genuine disjoint 16-point signed
rows of amplitude four. Their union spans the 14-dimensional quotient. -/
theorem period_branches {n} (f : Cube (n+1) → Int) (hw : CubeWitness (n+1) f)
    (d : Cube (n+1)) (hd : d ≠ origin (n+1))
    (period : pairSum (n+1) (fun t => atMag 1 (f t)) d = 32) :
    ∃ g : Bool → Cube n → Int,
      (∀ b t, signedOrZero (g b t)) ∧ (∀ b, countMag n 1 (g b) = 16) ∧
      (∀ b y, walsh n (g b) y = 4 ∨ walsh n (g b) y = -4) ∧
      (∀ t, g false t = 0 ∨ g true t = 0) ∧
      (∀ y k, (∀ t, g false t ≠ 0 ∨ g true t ≠ 0 → character n t y = k) → y = origin n) := by
  let c := chooseAxis n d hd
  let h := fun t => f (c.pos t)
  have wh : CubeWitness (n+1) h := frame_witness c f hw
  have h32 : pairsAt n 1 h = 32 := by
    have e := frame_pairs c (fun t => atMag 1 (f t)) (headDir n) (head_nonzero n)
    rw [frame_head,head_pairs,period] at e
    exact e
  let g := fun b t => fold n h b t / 2
  have cts (b) := first_fold n h wh.2.1 wh.2.2.2 b
  have mag (b t) : atMag 1 (fold n h b t) = 0 := by
    have hz := (cts b).2.1
    have tbound := point_le_total (fun v => atMag 1 (fold n h b v)) (fun v => by
      dsimp only; unfold atMag; split <;> decide) t
    change atMag 1 (fold n h b t) ≤ countMag n 1 (fold n h b) at tbound
    rw [h32] at hz
    have nonneg : 0 ≤ atMag 1 (fold n h b t) := by unfold atMag; split <;> decide
    omega
  have row (b t) : fold n h b t = 0 ∨ fold n h b t = 2 ∨ fold n h b t = -2 := by
    have hm := mag b t
    rcases wh.2.1 (false,t) with l|l|l <;> rcases wh.2.1 (true,t) with r|r|r <;>
      cases b <;> simp [fold,l,r,atMag] at hm ⊢
  have twice (b) : fold n h b = fun t => 2*g b t := by
    funext t; rcases row b t with v|v|v <;> simp [g,v]
  refine ⟨g,?_,?_,?_,?_,?_⟩
  · intro b t; rcases row b t with v|v|v <;> simp [signedOrZero,g,v]
  · intro b
    have eq (t) : atMag 1 (g b t) = atMag 2 (fold n h b t) := by
      rcases row b t with v|v|v <;> simp [g,atMag,v]
    have he : countMag n 1 (g b) = countMag n 2 (fold n h b) := congrArg (total n) (funext eq)
    have z := (cts b).2.2; omega
  · intro b x
    have sq := flat_fold n h 64 wh.2.2.2 b x
    have sign := signs_of_square _ sq
    rw [twice,walsh_twice] at sign
    omega
  · intro t
    have sm := mag false t
    rcases wh.2.1 (false,t) with l|l|l <;> rcases wh.2.1 (true,t) with r|r|r <;>
      simp [g,fold,l,r,atMag] at sm ⊢
  · intro y k con
    have e : (false,y) = origin (n+1) := wh.1 (false,y) k (by
      intro t ht
      obtain ⟨b,t⟩ := t
      have nz : g false t ≠ 0 ∨ g true t ≠ 0 := by
        have sm := mag false t
        rcases wh.2.1 (false,t) with l|l|l <;> rcases wh.2.1 (true,t) with r|r|r <;>
          cases b <;> simp_all [atMag,g,fold]
      simpa [character] using con t nz)
    exact congrArg Prod.snd e

/-- A full support with a period is the affine union of two amplitude-four
rows in the quotient. Subadditivity of homogeneous rank bounds the
original dimension using the two amplitude-four row bounds. -/
theorem dimension_of_period {n} (f : Cube (n+1) → Int) (hw : CubeWitness (n+1) f)
    (d : Cube (n+1)) (hd : d ≠ origin (n+1))
    (period : pairSum (n+1) (fun t => atMag 1 (f t)) d = 32) : n+1 ≤ 14 := by
  obtain ⟨g,values,size,flat,_,full⟩ := period_branches f hw d hd period
  let a := foldSupport (g false)
  let b := foldSupport (g true)
  have rows (i : Bool) : PlaneFoldRow n (g i) := ⟨flat i,fun t => Or.inl (values i t)⟩
  have ha := GaussianRow.folded_row_budget (rows false)
  have hb := GaussianRow.folded_row_budget (rows true)
  have rank := PlaneRank.hRank_union a b [] (by simp) (by simp)
  have ne : a ++ b ≠ [] := by
    intro empty
    have e := List.append_eq_nil_iff.mp empty
    have zero : g false = fun _ => 0 := by
      funext t
      apply Classical.byContradiction; intro h
      have mem : t ∈ a := (mem_foldSupport _ _).mpr h
      rw [e.1] at mem
      contradiction
    have h := flat false (origin n)
    rw [zero,walsh_zero] at h
    omega
  have lo := PlaneRank.full_hRank (a++b) ne (fun y k con => full y k (by
    intro t ht
    apply con
    rcases ht with l|r
    · exact List.mem_append_left _ ((mem_foldSupport _ _).mpr l)
    · exact List.mem_append_right _ ((mem_foldSupport _ _).mpr r)))
  change PlaneRank.hRank a + _ ≤ 7 at ha
  change PlaneRank.hRank b + _ ≤ 7 at hb
  omega

/-- A full-dimensional 64-point witness in dimension 15 has no nonzero period. -/
theorem no_period_15 (f : Cube 15 → Int) (hw : CubeWitness 15 f)
    (d : Cube 15) (hd : d ≠ origin 15) :
    pairSum 15 (fun t => atMag 1 (f t)) d ≠ 32 := by
  intro period
  have h := dimension_of_period (n:=14) f hw d hd period
  omega

end Walsh64.Period
