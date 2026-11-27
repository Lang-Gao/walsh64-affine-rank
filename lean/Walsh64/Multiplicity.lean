import Walsh64.Fourier

namespace Walsh64

theorem corr_add_left (n) (p q g : Cube n → Int) (d : Cube n) :
    corr n (fun x => p x + q x) g d = corr n p g d + corr n q g d := by
  induction n with
  | zero => exact Int.add_mul _ _ _
  | succ n ih =>
    obtain ⟨b,d⟩ := d
    simp only [corr,ih]; omega

private theorem corr_sub_left (n) (p q g : Cube n → Int) (d : Cube n) :
    corr n (fun x => p x - q x) g d = corr n p g d - corr n q g d := by
  induction n with
  | zero => exact Int.sub_mul _ _ _
  | succ n ih =>
    obtain ⟨b,d⟩ := d
    simp only [corr,ih]; omega

/-- For disjoint 0/1 sign-class indicators p,q, p+q is the unsigned
support. Each mixed pair provides exactly one positive-first endpoint. -/
theorem half_pairs (n) (p q : Cube n → Int) (a : Int)
    (flat : ∀ x, walsh n (fun t => p t - q t) x * walsh n (fun t => p t - q t) x = a)
    (d : Cube n) (hd : d ≠ origin n) :
    pairSum n (fun t => p t + q t) d = 2 * corr n p q d := by
  have h := flat_correlation_zero n _ a flat d hd
  have k := corr_double n (fun t => p t + q t) d hd
  rw [corr_sub_left, corr_symm n p, corr_symm n q, corr_sub_left, corr_sub_left,
    corr_symm n q p] at h
  rw [corr_add_left, corr_symm n p, corr_symm n q, corr_add_left, corr_add_left,
    corr_symm n q p] at k
  omega

private def degreeSum (adj : α → α → Bool) (xs ys : List α) : Nat :=
  (xs.map (fun x => ys.countP (adj x))).sum

private theorem sum_consColumn (adj : α → α → Bool) (a : α) (xs ys : List α) :
    degreeSum adj xs (a::ys) = degreeSum adj xs ys + xs.countP (fun x => adj x a) := by
  induction xs with
  | nil => simp [degreeSum]
  | cons b xs ih =>
    simp only [degreeSum, List.map_cons, List.sum_cons] at ih ⊢
    rw [List.countP_cons (a := a), List.countP_cons (a := b)]
    omega

theorem even_degree_sum (adj : α → α → Bool) (xs : List α)
    (sym : ∀ x y, adj x y = adj y x) (diag : ∀ x, adj x x = false) :
    degreeSum adj xs xs % 2 = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change (List.countP (adj a) (a::xs) + degreeSum adj xs (a::xs)) % 2 = 0
    rw [sum_consColumn, List.countP_cons, diag]
    have hi : (fun x => adj x a) = adj a := funext fun x => sym x a
    rw [hi]; simp only [Bool.false_eq_true, ↓reduceIte]; omega

private theorem odd_degree_rows (adj : α → α → Bool) (xs ys : List α)
    (h : ∀ x ∈ xs, ys.countP (adj x) % 2 = 1) :
    degreeSum adj xs ys % 2 = xs.length % 2 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have ha := h a (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    change (ys.countP (adj a) + degreeSum adj xs ys) % 2 = (xs.length + 1) % 2
    omega

/-- Odd many same-sign neighbours and the symmetric negative-plane
incidence relation force an even half-multiplicity. Here the input
identifying row degrees with pair counts is explicit. -/
theorem four_from_incidence (xs : List α) (adj : α → α → Bool) (t : α → Nat)
    (odd : xs.length % 2 = 1) (sym : ∀ x y, adj x y = adj y x)
    (diag : ∀ x, adj x x = false) (row : ∀ x ∈ xs, t x = 2 * xs.countP (adj x))
    (bound : ∀ x ∈ xs, 0 < t x ∧ t x ≤ 6) : ∃ x ∈ xs, t x = 4 := by
  apply Classical.byContradiction
  intro no
  have h (x) (hx : x ∈ xs) : xs.countP (adj x) % 2 = 1 := by
    have ne : t x ≠ 4 := fun he => no ⟨x,hx,he⟩
    have he := row x hx
    have hb := bound x hx
    omega
  have he := even_degree_sum adj xs sym diag
  have ho := odd_degree_rows adj xs xs h
  omega

end Walsh64
