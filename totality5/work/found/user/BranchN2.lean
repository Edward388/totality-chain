/-
  Branch N: from the identity to the triangle, and everything from the triangle.
  Core Lean 4, no Mathlib.  TR numbers refer to the items of the branch.

  found/user/BranchN2 — the axiom-free version of
  the user's BranchN.lean (original untouched): same
  theorem names and statements, except that the equations between relations
  (eq_join_eq, eq_rev, rjoin_eq, eq_rjoin, rrev_rjoin, tri_map_eq, part_join)
  are stated pointwise with ↔ instead of = (no funext, no propext), and the
  finite checks are closed by kernel computation (rfl) instead of
  `decide +kernel`; `act` looks up with a hand-written getD' because core's
  List.getD depends on propext.
-/

namespace BranchN

section Relations

variable {A B C : Type}

abbrev Rel (A B : Type) := A → B → Prop
abbrev rjoin (R : Rel A B) (S : Rel B C) : Rel A C := fun x z => ∃ y, R x y ∧ S y z
abbrev rrev (R : Rel A B) : Rel B A := fun y x => R x y
abbrev eqRel (A : Type) : Rel A A := fun x y => x = y
abbrev sub (R S : Rel A B) : Prop := ∀ x y, R x y → S x y

/-! ## TR3, TR4: the triangle for equations -/

theorem tr3 {a x : A} (p : a = x) : p.trans p.symm = rfl := rfl
theorem tr3' {a x : A} (p : a = x) : (rfl : a = a).trans p = p := rfl
/-- TR4: p ; p° ; p = p -/
theorem tr4 {a x : A} (p : a = x) : (p.trans p.symm).trans p = p := rfl

/-! ## TR5, TR6: equality as a relation; join of relations -/

theorem eq_join_eq : ∀ x z : A, rjoin (eqRel A) (eqRel A) x z ↔ eqRel A x z := by
  intro x z
  constructor
  · intro ⟨y, e1, e2⟩
    exact e1.trans e2
  · intro e
    exact ⟨x, rfl, e⟩

theorem eq_rev : ∀ x y : A, rrev (eqRel A) x y ↔ eqRel A x y := by
  intro x y
  constructor
  · intro e
    exact e.symm
  · intro e
    exact e.symm

theorem rjoin_eq (R : Rel A B) : ∀ x z, rjoin R (eqRel B) x z ↔ R x z := by
  intro x z
  constructor
  · intro ⟨y, r, e⟩
    exact e ▸ r
  · intro r
    exact ⟨z, r, rfl⟩

theorem eq_rjoin (R : Rel A B) : ∀ x z, rjoin (eqRel A) R x z ↔ R x z := by
  intro x z
  constructor
  · intro ⟨y, e, r⟩
    exact e ▸ r
  · intro r
    exact ⟨x, rfl, r⟩

theorem rrev_rjoin (R : Rel A B) (S : Rel B C) :
    ∀ z x, rrev (rjoin R S) z x ↔ rjoin (rrev S) (rrev R) z x := by
  intro z x
  constructor
  · intro ⟨y, r, s⟩
    exact ⟨y, s, r⟩
  · intro ⟨y, s, r⟩
    exact ⟨y, r, s⟩

/-! ## TR7: one half holds for every relation -/

theorem half_always (R : Rel A B) : sub R (rjoin (rjoin R (rrev R)) R) :=
  fun x y h => ⟨x, ⟨y, h, h⟩, h⟩

/-- the other half: this is what "having the triangle" asks -/
abbrev Tri (R : Rel A B) : Prop := sub (rjoin (rjoin R (rrev R)) R) R

/-! ## TR8-TR13: maps; unit, counit, the triangle for maps -/

abbrev graphOf (f : A → B) : Rel A B := fun x y => f x = y

/-- TR9: the unit -/
theorem unit_map (f : A → B) : sub (eqRel A) (rjoin (graphOf f) (rrev (graphOf f))) := by
  intro x x' e
  cases e
  exact ⟨f x, rfl, rfl⟩

/-- TR10: the counit -/
theorem counit_map (f : A → B) : sub (rjoin (rrev (graphOf f)) (graphOf f)) (eqRel B) := by
  intro y y' h
  match h with
  | ⟨_, p, q⟩ => exact p.symm.trans q

/-- TR11: the triangle for maps, as the half that is asked -/
theorem tri_map (f : A → B) : Tri (graphOf f) := by
  intro x y h
  match h with
  | ⟨_, ⟨_, p, q⟩, r⟩ => exact p.trans (q.symm.trans r)

/-- TR11: with TR7, the equation -/
theorem tri_map_eq (f : A → B) :
    ∀ x y, rjoin (rjoin (graphOf f) (rrev (graphOf f))) (graphOf f) x y ↔ graphOf f x y := by
  intro x y
  constructor
  · exact tri_map f x y
  · exact half_always (graphOf f) x y

/-- TR13: reversed, it is again a triangle -/
theorem tri_rev (R : Rel A B) (h : Tri R) : Tri (rrev R) := by
  intro y x hh
  match hh with
  | ⟨y', ⟨x', r1, r2⟩, r3⟩ => exact h x y ⟨x', ⟨y', r3, r2⟩, r1⟩

/-! ## TR14-TR17: kernel and image are fixed by join and by reverse -/

abbrev ker (R : Rel A B) : Rel A A := rjoin R (rrev R)
abbrev im (R : Rel A B) : Rel B B := rjoin (rrev R) R

/-- TR15: symmetric -/
theorem ker_symm (R : Rel A B) (x y : A) : ker R x y → ker R y x := by
  intro ⟨b, r1, r2⟩
  exact ⟨b, r2, r1⟩

/-- TR14: transitive, from the triangle -/
theorem ker_trans (R : Rel A B) (h : Tri R) (x y z : A) :
    ker R x y → ker R y z → ker R x z := by
  intro ⟨b, r1, r2⟩ ⟨c, r3, r4⟩
  exact ⟨c, h x c ⟨y, ⟨b, r1, r2⟩, r3⟩, r4⟩

theorem im_symm (R : Rel A B) (y y' : B) : im R y y' → im R y' y := by
  intro ⟨a, r1, r2⟩
  exact ⟨a, r2, r1⟩

theorem im_trans (R : Rel A B) (h : Tri R) (y y' y'' : B) :
    im R y y' → im R y' y'' → im R y y'' := by
  intro ⟨a, r1, r2⟩ ⟨c, r3, r4⟩
  exact ⟨a, r1, h a y'' ⟨c, ⟨y', r2, r3⟩, r4⟩⟩

/-- TR22: for a map, the kernel is reflexive (the unit) -/
theorem ker_refl_map (f : A → B) (x : A) : ker (graphOf f) x x := ⟨f x, rfl, rfl⟩
/-- TR16: for a map, the kernel is "f x = f x'" -/
theorem ker_map (f : A → B) (x x' : A) : ker (graphOf f) x x' ↔ f x = f x' := by
  constructor
  · intro ⟨_, p, q⟩
    exact p.trans q.symm
  · intro e
    exact ⟨f x, rfl, e.symm⟩
/-- TR21: for a map, the image is a part: inside equality (the counit) -/
theorem im_part_map (f : A → B) : sub (im (graphOf f)) (eqRel B) := counit_map f

/-! ## TR18, TR19: a relation with the triangle is an isomorphism kernel → image -/

/-- things the same in the kernel go to the same things -/
theorem ker_respects (R : Rel A B) (h : Tri R) (x x' : A) (y : B) :
    ker R x x' → R x y → R x' y := by
  intro ⟨b, r1, r2⟩ r
  exact h x' y ⟨x, ⟨b, r2, r1⟩, r⟩

/-- and only those -/
theorem ker_exact (R : Rel A B) (x x' : A) (y : B) : R x y → R x' y → ker R x x' :=
  fun r r' => ⟨y, r, r'⟩

/-- the values are the same in the image -/
theorem im_exact (R : Rel A B) (x : A) (y y' : B) : R x y → R x y' → im R y y' :=
  fun r r' => ⟨x, r, r'⟩

/-- and whatever is the same in the image is also a value -/
theorem im_respects (R : Rel A B) (h : Tri R) (x : A) (y y' : B) :
    im R y y' → R x y → R x y' := by
  intro ⟨a, r1, r2⟩ r
  exact h x y' ⟨a, ⟨y, r, r1⟩, r2⟩

/-! ## TR20-TR23: membership, parts, meet -/

/-- a part, as a relation inside equality -/
abbrev partRel (S : A → Prop) : Rel A A := fun x y => x = y ∧ S x

/-- membership is the diagonal of the part -/
theorem mem_diag (S : A → Prop) (x : A) : partRel S x x ↔ S x :=
  ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩

theorem part_le_eq (S : A → Prop) : sub (partRel S) (eqRel A) := fun _ _ h => h.1

/-- TR23: the join of two parts is their meet -/
theorem part_join (S T : A → Prop) :
    ∀ x y, rjoin (partRel S) (partRel T) x y ↔ partRel (fun x => S x ∧ T x) x y := by
  intro x y
  constructor
  · intro ⟨m, ⟨e1, s⟩, ⟨e2, t⟩⟩
    cases e1
    cases e2
    exact ⟨rfl, s, t⟩
  · intro ⟨e, s, t⟩
    cases e
    exact ⟨x, ⟨rfl, s⟩, ⟨rfl, t⟩⟩

end Relations

/-! ## TR24: inclusion and exclusion, counted -/

def cnt (n : Nat) (p : Nat → Bool) : Nat := ((List.range n).filter p).length

def m2 (x : Nat) : Bool := x % 2 == 0
def m3 (x : Nat) : Bool := x % 3 == 0
def m5 (x : Nat) : Bool := x % 5 == 0

theorem incl_excl_two :
    cnt 30 (fun x => m2 x || m3 x) + cnt 30 (fun x => m2 x && m3 x)
      = cnt 30 m2 + cnt 30 m3 := rfl

theorem incl_excl_three :
    cnt 30 (fun x => m2 x || m3 x || m5 x) + cnt 30 (fun x => m2 x && m3 x)
        + cnt 30 (fun x => m2 x && m5 x) + cnt 30 (fun x => m3 x && m5 x)
      = cnt 30 m2 + cnt 30 m3 + cnt 30 m5 + cnt 30 (fun x => m2 x && m3 x && m5 x) :=
  rfl

/-- the exclusion of a join of exclusions -/
theorem union_is_excl :
    (List.range 30).all (fun x => (m2 x || m3 x) == !((!m2 x) && (!m3 x))) = true :=
  rfl

/-! ## TR25-TR32: groups, on the six isomorphisms of three things -/

abbrev Perm := List Nat

def e : Perm := [0, 1, 2]
def s01 : Perm := [1, 0, 2]
def s12 : Perm := [0, 2, 1]
def s02 : Perm := [2, 1, 0]
def c1 : Perm := [1, 2, 0]
def c2 : Perm := [2, 0, 1]

def perms : List Perm := [e, s01, s12, s02, c1, c2]

/-- `List.getD` of core depends on propext, so the lookup is written out here -/
def getD' : List Nat → Nat → Nat → Nat
  | [], _, d => d
  | a :: _, 0, _ => a
  | _ :: l, n + 1, d => getD' l n d

def act (p : Perm) (i : Nat) : Nat := getD' p i 0
/-- join: first q, then p -/
def mul (p q : Perm) : Perm := [0, 1, 2].map (fun i => act p (act q i))
def inv (p : Perm) : Perm := (perms.find? (fun q => mul p q == e)).getD e

def setMul (X Y : List Perm) : List Perm :=
  perms.filter (fun z => X.any fun x => Y.any fun y => mul x y == z)
def setInv (X : List Perm) : List Perm := perms.filter (fun z => X.contains (inv z))
def sameSet (X Y : List Perm) : Bool := perms.all (fun z => X.contains z == Y.contains z)

/-- TR25: the laws of a group -/
theorem grp_id : perms.all (fun g => mul e g == g && mul g e == g) = true := rfl
theorem grp_inv : perms.all (fun g => mul g (inv g) == e && mul (inv g) g == e) = true :=
  rfl
theorem grp_assoc :
    perms.all (fun g => perms.all fun h => perms.all fun k =>
      mul (mul g h) k == mul g (mul h k)) = true := rfl
/-- TR4 for a group: g ; g° ; g = g -/
theorem grp_triangle : perms.all (fun g => mul (mul g (inv g)) g == g) = true :=
  rfl
/-- the only idempotent is the identity -/
theorem grp_idem : perms.all (fun g => (mul g g != g) || (g == e)) = true := rfl

/-- two exchanges that share a place do not commute -/
theorem not_abelian : mul s01 s12 ≠ mul s12 s01 := fun h =>
  have h' : (1 : Nat) = 2 := congrArg (fun l : List Nat => getD' l 0 0) h
  Nat.noConfusion (Nat.succ.inj h')
theorem braid : mul s01 (mul s12 s01) = mul s12 (mul s01 s12) := rfl

/-- TR28: a subgroup is fixed by reverse and by join -/
def H : List Perm := [e, s01]
def A3 : List Perm := [e, c1, c2]

theorem H_rev : sameSet (setInv H) H = true := rfl
theorem H_join : sameSet (setMul H H) H = true := rfl
theorem A3_rev : sameSet (setInv A3) A3 = true := rfl
theorem A3_join : sameSet (setMul A3 A3) A3 = true := rfl

/-- TR27: every class has the triangle, and X° ; X is the subgroup -/
theorem class_triangle :
    perms.all (fun g =>
      sameSet (setMul (setMul (setMul [g] H) (setInv (setMul [g] H))) (setMul [g] H))
        (setMul [g] H)) = true := rfl
theorem class_gives_subgroup :
    perms.all (fun g => sameSet (setMul (setInv (setMul [g] H)) (setMul [g] H)) H) = true :=
  rfl

/-- TR29: all classes have as many things as H, and 6 = 3 · 2 -/
theorem class_size : perms.all (fun g => (setMul [g] H).length == H.length) = true :=
  rfl
theorem lagrange : perms.length = 3 * H.length := rfl

/-- TR30: A3 is normal and its classes are a group; H is not normal -/
theorem A3_normal :
    perms.all (fun g => sameSet (setMul [g] A3) (setMul A3 [g])) = true := rfl
theorem H_not_normal :
    perms.all (fun g => sameSet (setMul [g] H) (setMul H [g])) = false := rfl
theorem quotient_join :
    perms.all (fun g => perms.all fun g' =>
      sameSet (setMul (setMul [g] A3) (setMul [g'] A3)) (setMul [mul g g'] A3)) = true :=
  rfl

/-- TR31: a map of groups to the two values; its kernel is A3 -/
def sgn (p : Perm) : Nat := if A3.contains p then 0 else 1

theorem sgn_keeps_join :
    perms.all (fun g => perms.all fun h => sgn (mul g h) == (sgn g + sgn h) % 2) = true :=
  rfl
theorem sgn_kernel : sameSet (perms.filter (fun g => sgn g == 0)) A3 = true :=
  rfl
/-- G / K has as many things as the image -/
theorem first_iso_count :
    perms.length = A3.length * ((List.range 2).filter (fun v => perms.any fun g => sgn g == v)).length :=
  rfl

/-- TR32: orbit and the part fixing a thing -/
def orbit0 : List Nat := (List.range 3).filter (fun j => perms.any fun g => act g 0 == j)
def fix0 : List Perm := perms.filter (fun g => act g 0 == 0)

theorem orbit_stabilizer : perms.length = orbit0.length * fix0.length := rfl
theorem fix0_is_subgroup :
    (sameSet (setInv fix0) fix0 && sameSet (setMul fix0 fix0) fix0) = true := rfl

end BranchN

#print axioms BranchN.tr3
#print axioms BranchN.tr3'
#print axioms BranchN.tr4
#print axioms BranchN.eq_join_eq
#print axioms BranchN.eq_rev
#print axioms BranchN.rjoin_eq
#print axioms BranchN.eq_rjoin
#print axioms BranchN.rrev_rjoin
#print axioms BranchN.half_always
#print axioms BranchN.unit_map
#print axioms BranchN.counit_map
#print axioms BranchN.tri_map
#print axioms BranchN.tri_map_eq
#print axioms BranchN.tri_rev
#print axioms BranchN.ker_symm
#print axioms BranchN.ker_trans
#print axioms BranchN.im_symm
#print axioms BranchN.im_trans
#print axioms BranchN.ker_refl_map
#print axioms BranchN.ker_map
#print axioms BranchN.im_part_map
#print axioms BranchN.ker_respects
#print axioms BranchN.ker_exact
#print axioms BranchN.im_exact
#print axioms BranchN.im_respects
#print axioms BranchN.mem_diag
#print axioms BranchN.part_le_eq
#print axioms BranchN.part_join
#print axioms BranchN.incl_excl_two
#print axioms BranchN.incl_excl_three
#print axioms BranchN.union_is_excl
#print axioms BranchN.grp_id
#print axioms BranchN.grp_inv
#print axioms BranchN.grp_assoc
#print axioms BranchN.grp_triangle
#print axioms BranchN.grp_idem
#print axioms BranchN.not_abelian
#print axioms BranchN.braid
#print axioms BranchN.H_rev
#print axioms BranchN.H_join
#print axioms BranchN.A3_rev
#print axioms BranchN.A3_join
#print axioms BranchN.class_triangle
#print axioms BranchN.class_gives_subgroup
#print axioms BranchN.class_size
#print axioms BranchN.lagrange
#print axioms BranchN.A3_normal
#print axioms BranchN.H_not_normal
#print axioms BranchN.quotient_join
#print axioms BranchN.sgn_keeps_join
#print axioms BranchN.sgn_kernel
#print axioms BranchN.first_iso_count
#print axioms BranchN.orbit_stabilizer
#print axioms BranchN.fix0_is_subgroup
