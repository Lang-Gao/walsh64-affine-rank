import Std

namespace Walsh64.OddRankCounting

/-- The integer inequality is tight for six and seven incidences. -/
theorem degree_tangent (k : Nat) : 12*k ≤ k*(k-1) + 42 := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => decide
  | j+7 =>
    rw [show j+7-1 = j+6 by omega]
    simp only [Nat.add_mul,Nat.mul_add]
    omega

/-- Each column contributes its ordered pairs of different incident rows. -/
theorem incidence_tangent (ds : List Nat) :
    12 * ds.sum ≤ (ds.map (fun k => k*(k-1))).sum + 42 * ds.length := by
  induction ds with
  | nil => decide
  | cons k ds ih =>
    have one := degree_tangent k
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    omega

def Relevant (n : Nat) : Prop := n = 32 ∨ n = 36 ∨ n = 40 ∨ n = 44 ∨ n = 48

/-- If all used directions had at least eight pairs, the basis and
new-direction incidence counts would exceed the total pair budget. -/
theorem small_direction_count {n b N : Nat} (sizes : Relevant n)
    (basis : b = n/4+2) (outside : N = n-b) (ds : List Nat)
    (mass : N*(b-3) ≤ ds.sum)
    (overlap : (ds.map (fun k => k*(k-1))).sum ≤ 2*N*(N-1))
    (pack : 8*(b*(b-1)/2 + ds.length) ≤ n*(n-1)/2) : False := by
  have tangent := incidence_tangent ds
  subst N; subst b
  rcases sizes with rfl|rfl|rfl|rfl|rfl <;>
    simp at mass overlap pack <;> omega

private def degrees (X : List α) (Y : List β) (rel : α → β → Bool) :=
  Y.map (fun d => X.countP (fun x => rel x d))

private theorem mass_cons (x : α) (X : List α) (Y : List β) (rel : α → β → Bool) :
    (degrees (x::X) Y rel).sum = (degrees X Y rel).sum + Y.countP (rel x) := by
  induction Y with
  | nil => rfl
  | cons d ds ih =>
    change (x::X).countP _ + (degrees (x::X) ds rel).sum = _ + _
    change _ = (X.countP _ + (degrees X ds rel).sum) + _
    cases h : rel x d <;> simp [ih,List.countP_cons,h] <;> omega

private theorem mass_lower (X : List α) (Y : List β) (rel : α → β → Bool)
    (k : Nat) (rows : ∀ x ∈ X, k ≤ Y.countP (rel x)) :
    X.length*k ≤ (degrees X Y rel).sum := by
  induction X with
  | nil => simp
  | cons x X ih =>
    have back := ih (fun z hz => rows z (List.mem_cons_of_mem _ hz))
    have front := rows x (by simp)
    rw [mass_cons,List.length_cons,Nat.succ_mul]; omega

private def shared (x : α) (X : List α) (Y : List β) (rel : α → β → Bool) :=
  (Y.map (fun d => if rel x d then X.countP (fun z => rel z d) else 0)).sum

private theorem zero_sum (Y : List β) : (Y.map (fun _ => (0 : Nat))).sum = 0 := by
  induction Y with
  | nil => rfl
  | cons d ds ih => simp [ih]

private theorem shared_cons (x z : α) (X : List α) (Y : List β) (rel : α → β → Bool) :
    shared x (z::X) Y rel =
      shared x X Y rel + Y.countP (fun d => rel x d && rel z d) := by
  induction Y with
  | nil => rfl
  | cons d ds ih =>
    change (if rel x d then (z::X).countP _ else 0) + shared x (z::X) ds rel = _
    change _ = ((if rel x d then X.countP _ else 0) + shared x X ds rel) + _
    cases h : rel x d <;> cases g : rel z d <;> simp [ih,List.countP_cons,h,g] <;> omega

private theorem shared_le (x : α) (X : List α) (Y : List β) (rel : α → β → Bool)
    (atMost : ∀ z ∈ X, Y.countP (fun d => rel x d && rel z d) ≤ 2) :
    shared x X Y rel ≤ 2*X.length := by
  induction X with
  | nil => simp [shared,zero_sum]
  | cons z X ih =>
    have back := ih (fun t ht => atMost t (List.mem_cons_of_mem _ ht))
    have front := atMost z (by simp)
    rw [shared_cons,List.length_cons]; omega

private def collisions (ds : List Nat) := (ds.map (fun k => k*(k-1))).sum

private theorem pair_increment (k : Nat) : (k+1)*k = k*(k-1) + 2*k := by
  cases k with
  | zero => decide
  | succ k =>
    simp only [Nat.add_sub_cancel,Nat.succ_eq_add_one,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
    omega

private theorem collisions_cons (x : α) (X : List α) (Y : List β) (rel : α → β → Bool) :
    collisions (degrees (x::X) Y rel) = collisions (degrees X Y rel) + 2*shared x X Y rel := by
  induction Y with
  | nil => rfl
  | cons d ds ih =>
    let k := X.countP (fun z => rel z d)
    let j := (x::X).countP (fun z => rel z d)
    change j*(j-1) + collisions (degrees (x::X) ds rel) =
      (k*(k-1) + collisions (degrees X ds rel)) + 2*((if rel x d then k else 0) + shared x X ds rel)
    cases h : rel x d
    · have e : j=k := by simp [j,k,List.countP_cons,h]
      rw [e,ih]; simp; omega
    · have e : j=k+1 := by simp [j,k,List.countP_cons,h]
      rw [e,Nat.add_sub_cancel,pair_increment,ih]; simp; omega

private theorem collisions_upper (X : List α) (Y : List β) (rel : α → β → Bool)
    (nd : X.Nodup)
    (atMost : ∀ x ∈ X, ∀ z ∈ X, x ≠ z → Y.countP (fun d => rel x d && rel z d) ≤ 2) :
    collisions (degrees X Y rel) ≤ 2*X.length*(X.length-1) := by
  induction X with
  | nil => simp [collisions,degrees,Function.comp_def,zero_sum]
  | cons x X ih =>
    obtain ⟨fresh,unique⟩ := List.nodup_cons.mp nd
    have back := ih unique fun a ha b hb ne =>
      atMost a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb) ne
    have common := shared_le x X Y rel fun z hz =>
      atMost x (by simp) z (List.mem_cons_of_mem _ hz) (fun e => fresh (e ▸ hz))
    rw [collisions_cons,List.length_cons,Nat.add_sub_cancel,Nat.mul_assoc,pair_increment]
    rw [Nat.mul_assoc] at back
    omega

/-- Incidence form of the count. The old directions come from the
unordered pairs among the basis points. Y lists occupied new directions. -/
theorem small_direction_incidence {n b : Nat} (sizes : Relevant n) (basis : b = n/4+2)
    (X : List α) (Y : List β) (rel : α → β → Bool) (nd : X.Nodup)
    (outside : X.length = n-b) (mass : ∀ x ∈ X, b-3 ≤ Y.countP (rel x))
    (collision : ∀ x ∈ X, ∀ z ∈ X, x ≠ z → Y.countP (fun d => rel x d && rel z d) ≤ 2)
    (pack : 8*(b*(b-1)/2 + Y.length) ≤ n*(n-1)/2) : False := by
  apply small_direction_count sizes basis outside (degrees X Y rel) (mass_lower X Y rel _ mass)
    (collisions_upper X Y rel nd collision)
  simpa [degrees] using pack

end Walsh64.OddRankCounting
