import Walsh64.Coordinates

namespace Walsh64

def vxor : (n : Nat) → Cube n → Cube n → Cube n
  | 0, _, _ => ()
  | n+1, (a,s), (b,t) => (a ^^ b, vxor n s t)

theorem xor_twice (n) (u v : Cube n) : vxor n u (vxor n u v) = v := by
  induction n with
  | zero => cases v; rfl
  | succ n ih =>
    obtain ⟨a,u⟩ := u; obtain ⟨b,v⟩ := v
    cases a <;> cases b <;> simp [vxor, ih]

private theorem xor_cancel (n) (u v : Cube n) : vxor n u (vxor n v u) = v := by
  induction n with
  | zero => cases v; rfl
  | succ n ih =>
    obtain ⟨a,u⟩ := u; obtain ⟨b,v⟩ := v
    cases a <;> cases b <;> simp [vxor, ih]

theorem xor_origin_iff (n) (u v : Cube n) : vxor n u v = origin n ↔ u = v := by
  induction n with
  | zero => cases u; cases v; simp [vxor,origin]
  | succ n ih =>
    obtain ⟨a,u⟩ := u; obtain ⟨b,v⟩ := v
    change @Eq (Bool × Cube n) (a ^^ b, vxor n u v) (false, origin n) ↔
      @Eq (Bool × Cube n) (a,u) (b,v)
    cases a <;> cases b <;> simp [ih]

theorem xor_rotate (n) (u s v : Cube n) : vxor n u (vxor n s v) = vxor n v (vxor n s u) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a,u⟩ := u; obtain ⟨b,s⟩ := s; obtain ⟨c,v⟩ := v
    cases a <;> cases b <;> cases c <;> simp [vxor, ih u s v]

theorem xor_sandwich (n) (u v : Cube n) : vxor n u (vxor n v u) = v := xor_cancel n u v

def dotBit : (n : Nat) → Cube n → Cube n → Bool
  | 0, _, _ => false
  | n+1, (a,s), (b,t) => (a && b) ^^ dotBit n s t

private theorem dot_xor (n) (u v w : Cube n) :
    dotBit n (vxor n u v) w = (dotBit n u w ^^ dotBit n v w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a,u⟩ := u; obtain ⟨b,v⟩ := v; obtain ⟨c,w⟩ := w
    cases a <;> cases b <;> cases c <;> cases h : dotBit n u w <;>
      cases k : dotBit n v w <;> simp [dotBit, vxor, ih, h,k]

private theorem dot_origin (n) (u : Cube n) : dotBit n u (origin n) = false := by
  induction n with
  | zero => rfl
  | succ n ih => obtain ⟨a,u⟩ := u; simp [dotBit, origin, ih]

private theorem char_dot (n) (u v : Cube n) :
    character n u v = if dotBit n u v then -1 else 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a,u⟩ := u; obtain ⟨b,v⟩ := v
    cases a <;> cases b <;> cases h : dotBit n u v <;> simp [character, dotBit, ih, h]

theorem cube_mem (n) (v : Cube n) : v ∈ cubeList n := by
  induction n with
  | zero => cases v; simp [cubeList]
  | succ n ih => obtain ⟨a,v⟩ := v; cases a <;> simp [cubeList,ih]

private theorem xor_perm (n) (e : Cube n) : ((cubeList n).map (vxor n e)).Perm (cubeList n) := by
  induction n with
  | zero => exact .rfl
  | succ n ih =>
    obtain ⟨a,e⟩ := e
    have p (b : Bool) := (ih e).map (fun t => (b,t))
    simp only [List.map_map, Function.comp_def] at p
    cases a
    · simpa [cubeList, List.map_map, Function.comp_def, vxor] using (p false).append (p true)
    · simpa [cubeList, List.map_map, Function.comp_def, vxor] using
        ((p true).append (p false)).trans List.perm_append_comm

/-- An explicit frequency frame adapted to d, with its dual action. -/
structure Axis (n : Nat) (d : Cube (n+1)) where
  pos : Cube (n+1) → Cube (n+1)
  dual : Cube (n+1) → Cube (n+1)
  perm : ((cubeList (n+1)).map pos).Perm (cubeList (n+1))
  detects : ∀ x, dual x = origin (n+1) → x = origin (n+1)
  law : ∀ t x, dotBit (n+1) (pos t) (dual x) = dotBit (n+1) t x
  axis : ∀ t : Cube n, vxor (n+1) (pos (false,t)) (pos (true,t)) = d

private def shear (n) (e : Cube n) : Axis n (true,e) where
  pos := fun (b,t) => (b, if b then vxor n e t else t)
  dual := fun (b,x) => (b ^^ dotBit n e x,x)
  perm := by
    have p := (xor_perm n e).map (fun t => (true,t))
    simpa [cubeList, List.map_map, Function.comp_def] using
      p.append_left ((cubeList n).map (fun t => (false,t)))
  detects := by
    intro ⟨b,x⟩ h
    have hx : x = origin n := congrArg Prod.snd h
    subst x
    have hb := congrArg Prod.fst h
    have hb' : b = false := by simpa [origin,dot_origin] using hb
    subst b; rfl
  law := by
    intro ⟨a,t⟩ ⟨b,x⟩
    cases a <;> cases b <;> cases h : dotBit n e x <;> cases k : dotBit n t x <;>
      simp [dotBit, dot_xor, h,k]
  axis := by intro t; simp [vxor,xor_cancel]

private theorem swap_perm (n) :
    ((cubeList (n+2)).map (fun (a,b,t) => (b,a,t))).Perm (cubeList (n+2)) := by
  let block (a b : Bool) := (cubeList n).map (fun t => (a,b,t))
  have h := (List.perm_append_comm (l₁ := block true false) (l₂ := block false true)).append_right (block true true)
  simpa [cubeList, List.map_map, Function.comp_def, block, List.append_assoc] using
    h.append_left (block false false)

private def tailAxis (n) (e : Cube (n+1)) (c : Axis n e) : Axis (n+1) (false,e) where
  pos := fun (a,b,t) => (b,c.pos (a,t))
  dual := fun (a,b,t) => (b,c.dual (a,t))
  perm := by
    let lift : Cube (n+2) → Cube (n+2) := fun (b,t) => (b,c.pos t)
    have h := (swap_perm n).map lift
    have p (b : Bool) := c.perm.map (fun t => (b,t))
    have hl : ((cubeList (n+2)).map lift).Perm (cubeList (n+2)) := by
      simpa only [cubeList, lift, List.map_append, List.map_map, Function.comp_def] using
        (p false).append (p true)
    simpa only [lift, List.map_map, Function.comp_def] using h.trans hl
  detects := by
    intro ⟨a,b,t⟩ h
    have hb : b = false := congrArg Prod.fst h
    have ht := c.detects (a,t) (congrArg Prod.snd h)
    have ha : a = false := congrArg Prod.fst ht
    have he : t = origin n := congrArg Prod.snd ht
    subst a; subst b; subst t; rfl
  law := by
    intro ⟨a,b,t⟩ ⟨u,v,x⟩
    change ((b && v) ^^ dotBit (n+1) (c.pos (a,t)) (c.dual (u,x))) = _
    rw [c.law]
    simp only [dotBit, Bool.xor_left_comm]
  axis := by
    intro ⟨b,t⟩
    change (b ^^ b, vxor (n+1) (c.pos (false,t)) (c.pos (true,t))) = _
    rw [c.axis]; cases b <;> rfl

def chooseAxis (n) (d : Cube (n+1)) (hd : d ≠ origin (n+1)) : Axis n d := by
  induction n with
  | zero =>
    obtain ⟨a,t⟩ := d; cases t; cases a
    · exact (hd rfl).elim
    · exact shear 0 ()
  | succ n ih =>
    obtain ⟨a,t⟩ := d; cases a
    · exact tailAxis n t (ih t (fun he => hd (congrArg (fun z => (false,z)) he)))
    · exact shear (n+1) t

def Axis.coordinates {n d} (c : Axis n d) : Coordinates (n+1) where
  position := c.pos
  dual := c.dual
  phase := fun _ => 1
  isSign := fun _ => Or.inl rfl
  perm := c.perm
  law := by intro t x; simp only [Int.one_mul,char_dot,c.law]

end Walsh64
