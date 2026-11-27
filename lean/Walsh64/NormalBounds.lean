import Walsh64.RankReduction

namespace Walsh64

/-- A character constant on the odd support, normalized by its value there. -/
structure OddNormal {n} (a : Cube n → Int) where
  axis : Cube n
  sign : Int
  isSign : sign = 1 ∨ sign = -1
  constant : ∀ t, a t % 2 ≠ 0 → character n t axis = sign

def OddNormal.product {n a} (u v : @OddNormal n a) : OddNormal a where
  axis := vxor n u.axis v.axis
  sign := u.sign * v.sign
  isSign := by rcases u.isSign with h|h <;> rcases v.isSign with k|k <;> simp [h,k]
  constant := fun t h => by rw [character_xor,u.constant t h,v.constant t h]

private def outside (k v w : Int) := if v = k then 0 else w
private def cutValue {n a} (u : @OddNormal n a) (i : Cube n → Int) (t : Cube n) :=
  outside u.sign (character n t u.axis) (atMag 2 (i t))

private theorem cut_lower {n a i} (r : BranchPair n a i) (u : OddNormal a)
    (h : u.axis ≠ origin n) : 4 ≤ total n (cutValue u i) :=
  outside_four r _ h _ u.constant

private theorem two_cuts (k l x y w : Int) (hk : k=1 ∨ k= -1) (hl : l=1 ∨ l= -1)
    (hx : x=1 ∨ x= -1) (hy : y=1 ∨ y= -1) (hw : 0 ≤ w) :
    outside k x w + outside l y w + outside (k*l) (x*y) w ≤ 2*w := by
  rcases hk with h|h <;> rcases hl with j|j <;> rcases hx with p|p <;> rcases hy with q|q <;>
    simp [outside,h,j,p,q] <;> omega

theorem two_normals_need_six {n a i} (r : BranchPair n a i) (u v : OddNormal a)
    (hu : u.axis ≠ origin n) (hv : v.axis ≠ origin n) (huv : u.axis ≠ v.axis) :
    6 ≤ countMag n 2 i := by
  have h₁ := cut_lower r u hu
  have h₂ := cut_lower r v hv
  have h₃ := cut_lower r (u.product v) (fun h => huv ((xor_origin_iff _ _ _).mp h))
  have bound : total n (fun t => cutValue u i t + cutValue v i t + cutValue (u.product v) i t) ≤
      total n (fun t => 2*atMag 2 (i t)) := by
    apply total_mono; intro t
    simp only [cutValue,OddNormal.product,character_xor]
    apply two_cuts _ _ _ _ _ u.isSign v.isSign (character_sign _ _ _) (character_sign _ _ _)
    unfold atMag; split <;> decide
  rw [total_add,total_add,total_mul] at bound; unfold countMag; omega

private def signBit' (b : Bool) : Int := if b then -1 else 1

private theorem seven_bits :
    ∀ b c d : Bool, ∀ p q r : Bool, ∀ e : Bool,
      let x := signBit' b; let y := signBit' c; let z := signBit' d
      let k := signBit' p; let l := signBit' q; let m := signBit' r
      let w : Int := if e then 1 else 0
      outside k x w + outside l y w + outside m z w +
        outside (k*l) (x*y) w + outside (l*m) (y*z) w + outside (k*m) (x*z) w +
        outside ((k*l)*m) ((x*y)*z) w ≤ 4*w := by decide

private theorem signrep (x : Int) (h : x=1 ∨ x= -1) : ∃ b, x = signBit' b := by
  rcases h with h|h
  · exact ⟨false,h⟩
  · exact ⟨true,h⟩

private theorem seven_cuts (k l m x y z w : Int)
    (hk : k=1 ∨ k= -1) (hl : l=1 ∨ l= -1) (hm : m=1 ∨ m= -1)
    (hx : x=1 ∨ x= -1) (hy : y=1 ∨ y= -1) (hz : z=1 ∨ z= -1) (hw : w=0 ∨ w=1) :
    outside k x w + outside l y w + outside m z w +
      outside (k*l) (x*y) w + outside (l*m) (y*z) w + outside (k*m) (x*z) w +
      outside ((k*l)*m) ((x*y)*z) w ≤ 4*w := by
  obtain ⟨b,rfl⟩ := signrep _ hx; obtain ⟨c,rfl⟩ := signrep _ hy; obtain ⟨d,rfl⟩ := signrep _ hz
  obtain ⟨p,rfl⟩ := signrep _ hk; obtain ⟨q,rfl⟩ := signrep _ hl; obtain ⟨r,rfl⟩ := signrep _ hm
  rcases hw with h|h <;> subst w
  · exact seven_bits b c d p q r false
  · exact seven_bits b c d p q r true

/-- The odd support has affine codimension at most two. A third independent
normal would give seven cuts of size at least four, although each double
belongs to at most four of those cuts and at most six doubles exist. -/
theorem no_three_normals {n a i} (rows : BranchPair n a i) (u v w : OddNormal a)
    (hu : u.axis ≠ origin n) (hv : v.axis ≠ origin n) (hw : w.axis ≠ origin n)
    (huv : u.axis ≠ v.axis) (hvw : v.axis ≠ w.axis) (huw : u.axis ≠ w.axis) :
    (u.product v).axis = w.axis := by
  apply Classical.byContradiction; intro independent
  have h₁ := cut_lower rows u hu; have h₂ := cut_lower rows v hv; have h₃ := cut_lower rows w hw
  have h₄ := cut_lower rows (u.product v) (fun h => huv ((xor_origin_iff _ _ _).mp h))
  have h₅ := cut_lower rows (v.product w) (fun h => hvw ((xor_origin_iff _ _ _).mp h))
  have h₆ := cut_lower rows (u.product w) (fun h => huw ((xor_origin_iff _ _ _).mp h))
  have h₇ := cut_lower rows ((u.product v).product w) (fun h => independent ((xor_origin_iff _ _ _).mp h))
  have b : total n (fun t => cutValue u i t + cutValue v i t + cutValue w i t +
      cutValue (u.product v) i t + cutValue (v.product w) i t + cutValue (u.product w) i t +
      cutValue ((u.product v).product w) i t) ≤ total n (fun t => 4*atMag 2 (i t)) := by
    apply total_mono; intro t
    simp only [cutValue,OddNormal.product,character_xor]
    apply seven_cuts _ _ _ _ _ _ _ u.isSign v.isSign w.isSign
      (character_sign _ _ _) (character_sign _ _ _) (character_sign _ _ _)
    unfold atMag; split <;> simp
  simp only [total_add,total_mul] at b
  change _ ≤ 4*countMag n 2 i at b
  have h := rows.counts; omega

end Walsh64
