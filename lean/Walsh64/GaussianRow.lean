import Walsh64.FourOutsidePlane
import Walsh64.SubsetRank
import Walsh64.RowSpectrum

namespace Walsh64.GaussianRow

abbrev Term (n : Nat) := Cube n × Int
def Signs {n} (xs : List (Term n)) : Prop := ∀ e ∈ xs, e.2 = 1 ∨ e.2 = -1

private def rotate (k : Nat) (z : Int × Int) : Int :=
  match k % 4 with
  | 0 => z.1
  | 1 => -z.2
  | 2 => -z.1
  | _ => z.2

private def step (s : Int) (z : Int × Int) := (z.1 - s*z.2, z.2 + s*z.1)

private def minusPowers : Nat → Int × Int
  | 0 => (1,0)
  | q+1 => step (-1) (minusPowers q)

private def powers : Nat → Nat → Int × Int
  | 0, q => minusPowers q
  | p+1, q => step 1 (powers p q)

private theorem neg_power (p q : Nat) : powers p (q+1) = step (-1) (powers p q) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    simp only [powers,ih,step,Int.one_mul,Int.neg_mul]; congr 1 <;> omega

private theorem rotate_step (k : Nat) (s : Int) (z : Int × Int) :
    rotate k (step s z) = rotate k z + s * rotate (k+1) z := by
  have h : k%4=0 ∨ k%4=1 ∨ k%4=2 ∨ k%4=3 := by omega
  rcases h with h|h|h|h
  all_goals have h' : (k+1)%4=(k%4+1)%4 := by omega
  all_goals simp [rotate,h',h,step,Int.mul_neg] <;> omega

private theorem char_zero_left (n) (y : Cube n) : character n (origin n) y = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => obtain ⟨b,y⟩ := y; simp [origin,character,ih]

private theorem char_add (n) (p q y : Cube n) :
    character n (vxor n p q) y = character n p y * character n q y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a,p⟩ := p; obtain ⟨b,q⟩ := q; obtain ⟨c,y⟩ := y
    cases a <;> cases b <;> cases c <;> simp [vxor,character,ih,Int.neg_mul,Int.mul_neg]

private theorem wshift (n) (p : Cube n) (f : Cube n → Int) (y) :
    walsh n (fun t => f (vxor n p t)) y = character n p y * walsh n f y := by
  induction n with
  | zero => cases p; cases y; simp [walsh,character,vxor]
  | succ n ih =>
    obtain ⟨a,p⟩ := p; obtain ⟨b,y⟩ := y
    have l := ih p (fun t => f (false,t)) y
    have r := ih p (fun t => f (true,t)) y
    cases a <;> cases b <;> simp [walsh,character,vxor,Int.mul_sub,Int.mul_add,Int.neg_mul] <;> omega

private theorem wmul (n) (s : Int) (f : Cube n → Int) (y) :
    walsh n (fun t => s*f t) y = s*walsh n f y := by
  induction n with
  | zero => rfl
  | succ n ih => obtain ⟨b,y⟩ := y; cases b <;> simp [walsh,ih,Int.mul_add,Int.mul_sub]

/-- Real coefficient at v after expanding i^k times the product of
(1+i*s*chi_p) over the signed singleton positions. -/
def coefficient {n} (k : Nat) : List (Term n) → Cube n → Int
  | [], v => if v = origin n then rotate k (1,0) else 0
  | (p,s)::xs, v => coefficient k xs v + s * coefficient (k+1) xs (vxor n p v)

private def evalWord {n} (xs : List (Term n)) (y : Cube n) :=
  xs.map fun e => e.2 * character n e.1 y

private def value : List Int → Int × Int
  | [] => (1,0)
  | s::ss => step s (value ss)

private theorem wcoef {n} (xs : List (Term n)) (k) (y) :
    walsh n (coefficient k xs) y = rotate k (value (evalWord xs y)) := by
  induction xs generalizing k with
  | nil =>
    have eq : coefficient k ([] : List (Term n)) = spike n (rotate k (1,0)) := by
      funext v; by_cases h : v = origin n
      · subst v; simp [coefficient,spike_origin]
      · simp [coefficient,h,spike_off n _ _ h]
    rw [eq,walsh_spike]; rfl
  | cons e xs ih =>
    obtain ⟨p,s⟩ := e
    change walsh n (fun t => coefficient k xs t + s * coefficient (k+1) xs (vxor n p t)) y =
      rotate k (step (s*character n p y) (value (evalWord xs y)))
    rw [walsh_add,wmul,wshift,ih,ih,rotate_step,Int.mul_assoc]

private def prod : List Int → Int
  | [] => 1
  | x::xs => x*prod xs

private def negatives (xs : List Int) := xs.count (-1)
private def positives (xs : List Int) := xs.count 1

private theorem signs_word {n} {xs : List (Term n)} (hs : Signs xs) (y) :
    ∀ v ∈ evalWord xs y, v = 1 ∨ v = -1 := by
  intro v hv
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hv
  rcases hs e he with h|h <;> rcases character_sign n e.1 y with c|c <;> simp [h,c]

private theorem pos_power (p q : Nat) : powers (p+1) q = step 1 (powers p q) := rfl

private theorem word_stats (xs : List Int) (h : ∀ v ∈ xs, v=1 ∨ v= -1) :
    positives xs + negatives xs = xs.length ∧
    xs.sum = (positives xs : Int) - negatives xs ∧
    value xs = powers (positives xs) (negatives xs) ∧
    prod xs = (-1:Int)^(negatives xs) := by
  induction xs with
  | nil => decide
  | cons s ss ih =>
    obtain ⟨l,u,v,p⟩ := ih (fun x hx => h x (by simp [hx]))
    rcases h s (by simp) with rfl|rfl <;>
      simp [positives,negatives,List.count_cons,List.sum_cons,prod,value,l,u,v,p,
        pos_power, neg_power, Int.pow_succ,Int.neg_mul] at * <;> omega

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

private theorem rot_table :
    ∀ d : Fin 5, ∀ q : Fin 17, ∀ j : Fin 5,
    let e := 16-4*d.val
    let p := e-q.val
    q.val ≤ e → j.val ≤ d.val →
    let f := (p:Int) - q.val + 2*((d.val:Int)-2*j.val)
    (f = 4 ∨ f = -4) →
      rotate d.val (powers p q.val) = -((2:Int)^(e/2))*((-1:Int)^j.val) := by decide

def target {n} : List (Term n) → Cube n
  | [] => origin n
  | (p,_)::ds => vxor n p (target ds)

private def signProduct {n} (ds : List (Term n)) := prod (ds.map Prod.snd)

private theorem product_word {n} (ds : List (Term n)) (y) :
    prod (evalWord ds y) = signProduct ds * character n (target ds) y := by
  induction ds with
  | nil => simp [signProduct,evalWord,target,char_zero_left]
  | cons e ds ih =>
    obtain ⟨p,s⟩ := e
    change (s*character n p y)*prod (evalWord ds y) = (s*signProduct ds)*character n (vxor n p (target ds)) y
    rw [ih,char_add]; ac_rfl

private theorem product_sign {n} {ds : List (Term n)} (hs : Signs ds) :
    signProduct ds = 1 ∨ signProduct ds = -1 := by
  induction ds with
  | nil => exact Or.inl rfl
  | cons e ds ih =>
    have h := hs e (by simp)
    have j := ih (fun x hx => hs x (by simp [hx]))
    change e.2 * signProduct ds = 1 ∨ _
    rcases h with h|h <;> rcases j with j|j <;> simp [signProduct] at j ⊢ <;> simp [prod,h,j]

/-- With energy 16 and amplitude four, the whole rotated expansion
is a single spike on the sum of the doubled positions. -/
theorem spike_value {n} (es ds : List (Term n)) (he : Signs es) (hd : Signs ds)
    (energy : es.length + 4*ds.length = 16)
    (flat : ∀ y, ((evalWord es y).sum + 2*(evalWord ds y).sum = 4) ∨
                 ((evalWord es y).sum + 2*(evalWord ds y).sum = -4)) :
    coefficient ds.length es (target ds) = -((2:Int)^(es.length/2))*signProduct ds := by
  let m := -((2:Int)^(es.length/2))*signProduct ds
  let delta := fun v => spike n m (vxor n (target ds) v)
  have w (y) : walsh n (coefficient ds.length es) y = walsh n delta y := by
    rw [wcoef]; dsimp only [delta]; rw [wshift,walsh_spike]
    obtain ⟨eLen,eSum,ePow,_⟩ := word_stats (evalWord es y) (signs_word he y)
    obtain ⟨dLen,dSum,_,dProd⟩ := word_stats (evalWord ds y) (signs_word hd y)
    simp only [evalWord,List.length_map] at eLen dLen
    change positives (evalWord es y) + negatives (evalWord es y) = es.length at eLen
    change positives (evalWord ds y) + negatives (evalWord ds y) = ds.length at dLen
    obtain h := flat y
    rw [eSum,dSum] at h
    have tab := rot_table ⟨ds.length,by omega⟩
      ⟨negatives (evalWord es y),by omega⟩ ⟨negatives (evalWord ds y),by omega⟩
    dsimp only at tab
    have heq : 16-4*ds.length = es.length := by omega
    rw [heq,show es.length - negatives (evalWord es y) = positives (evalWord es y) by omega] at tab
    have v := tab (by omega) (by omega) (by omega)
    rw [ePow,v,← dProd,product_word]
    dsimp only [m]; ac_rfl
  have h := walsh_injective n _ _ w (target ds)
  change _ = spike n m (vxor n (target ds) (target ds)) at h
  rwa [(xor_origin_iff _ _ _).mpr rfl,spike_origin] at h

open SubsetRank PlaneRank

private def sites {n} (es : List (Term n)) := es.map Prod.fst

private theorem target_eq {n} (ds : List (Term n)) : target ds = xorAll (sites ds) := by
  induction ds with
  | nil => rfl
  | cons e ds ih => obtain ⟨p,s⟩ := e; exact congrArg (vxor n p) ih

private theorem coef_bound {n} (es : List (Term n)) (hs : Signs es) (k : Nat) (v : Cube n) :
    -(bucket (sites es) v : Int) ≤ coefficient k es v ∧ coefficient k es v ≤ (bucket (sites es) v : Int) := by
  induction es generalizing k v with
  | nil =>
    have z : rotate k (1,0) = 1 ∨ rotate k (1,0) = 0 ∨ rotate k (1,0) = -1 := by
      unfold rotate; split <;> decide
    by_cases eq : v = origin n
    · subst v; simp [sites,bucket,subsetSums,coefficient] <;> omega
    · simp [sites,bucket,subsetSums,coefficient,eq,Ne.symm eq]
  | cons e es ih =>
    obtain ⟨p,s⟩ := e
    have rest : Signs es := fun t ht => hs t (by simp [ht])
    have a := ih rest k v
    have b := ih rest (k+1) (vxor n p v)
    change -((bucket (p::sites es) v : Nat):Int) ≤ _ ∧ _ ≤ ((bucket (p::sites es) v : Nat):Int)
    rw [bucket_cons]; simp only [Int.natCast_add,coefficient]
    rcases hs (p,s) (by simp) with h|h <;> change s = _ at h <;> simp [h] <;> omega

private theorem empty_slack {n} (es : List (Term n)) (hs : Signs es) :
    2 ≤ (bucket (sites es) (origin n) : Int) + coefficient 0 es (origin n) := by
  induction es with
  | nil => simp [sites,bucket,subsetSums,coefficient,rotate]
  | cons e es ih =>
    obtain ⟨p,s⟩ := e
    have rest : Signs es := fun t ht => hs t (by simp [ht])
    have a := ih rest
    have b := coef_bound es rest 1 (vxor n p (origin n))
    change 2 ≤ (bucket (p::sites es) (origin n) : Int) + _
    rw [bucket_cons]; simp only [Int.natCast_add,coefficient]
    rcases hs (p,s) (by simp) with h|h <;> change s = _ at h <;> simp [h] <;> omega

/-- A flat signed row with d doubled and 16-4d singleton coefficients
has homogeneous support rank at most 7-d. The d=0 bound uses the
positive empty-subset contribution in the negative Gaussian spike. -/
theorem signed_rank_bound {n} (es ds : List (Term n)) (he : Signs es) (hd : Signs ds)
    (energy : es.length + 4*ds.length = 16)
    (flat : ∀ y, signedEval es y + 2*signedEval ds y = 4 ∨ signedEval es y + 2*signedEval ds y = -4) :
    rank (sites es ++ sites ds) + ds.length ≤ 7 := by
  have spike := spike_value es ds he hd energy flat
  have cb := coef_bound es he ds.length (target ds)
  rw [spike] at cb
  have positive : 0 < (2:Nat)^(es.length/2) := Nat.pow_pos (by decide)
  have lb : 2^(es.length/2) ≤ bucket (sites es) (target ds) := by
    have cast : ((2^(es.length/2) : Nat) : Int) = (2:Int)^(es.length/2) := by rw [Int.natCast_pow]; rfl
    rcases product_sign hd with h|h <;> simp only [h,Int.mul_one,Int.mul_neg,Int.neg_neg] at cb <;> omega
  have cap := bucket_le (sites es) (target ds)
  have len : (sites es).length = es.length := List.length_map _
  rw [len] at cap
  cases ds with
  | nil =>
    have sz : es.length = 16 := by simpa using energy
    have slack := empty_slack es he
    change coefficient 0 es (origin n) = _ at spike
    rw [sz] at spike; change coefficient 0 es (origin n) = -256 at spike
    rw [spike] at slack; rw [sz] at cap
    change bucket (sites es) (origin n) * 2^rank (sites es) ≤ 65536 at cap
    change rank (sites es ++ []) + 0 ≤ 7
    simp only [List.append_nil,Nat.add_zero]
    apply Classical.byContradiction; intro bad
    have hi : 256 ≤ 2^rank (sites es) := Nat.pow_le_pow_right (n:=2) (by decide) (show 8 ≤ _ by omega)
    have fail := Nat.mul_le_mul (show 258 ≤ bucket (sites es) (origin n) by omega) hi
    omega
  | cons h ds =>
    let d := h::ds
    have rel : InSpan (sites es) (xorAll (sites d)) := by
      rw [← target_eq]; exact bucket_span _ _ (by change 0 < bucket (sites es) (target (h::ds)); omega)
    have dep := rank_append_dep (sites es) (sites d) (by simp [d,sites]) rel
    have rk : rank (sites es) ≤ es.length/2 := by
      have bound := Nat.le_trans (Nat.mul_le_mul_right (2^rank (sites es)) lb) cap
      have sq : 2^es.length = 2^(es.length/2)*2^(es.length/2) := by
        rw [← Nat.pow_add]; congr 1 <;> omega
      rw [sq] at bound
      exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_of_mul_le_mul_left bound positive)
    have dl : (sites d).length = (h::ds).length := List.length_map _
    rw [dl] at dep
    change rank (sites es ++ sites d) + (h::ds).length ≤ 7
    omega

theorem folded_row_budget {n f} (row : PlaneFoldRow n f) :
    hRank (foldSupport f) + (foldDoubleSupport f).length ≤ 7 := by
  obtain ⟨he,hd,energy,flat,perm⟩ := row_spectrum_data row
  have bound := signed_rank_bound (rowSingles f) (rowDoubles f) he hd energy flat
  have hs : hRank (foldSupport f) ≤ rank (sites (rowSingles f) ++ sites (rowDoubles f)) := by
    apply rank_mono; intro x hx; apply InSpan.point
    have hx' := perm.mem_iff.mpr hx
    simpa [sites] using hx'
  have len : (rowDoubles f).length = (foldDoubleSupport f).length := List.length_map _
  omega

end Walsh64.GaussianRow
