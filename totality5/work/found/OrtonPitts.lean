/-
  T127 (core, first slices OP1–OP2). found/OrtonPitts — the interval and
  cofibrations as internal structure of a topos (Orton–Pitts style).

  The axioms are fields of a structure (hypotheses), never Lean axioms: the
  development is parametric in the topos E (here its internal language is
  read in Lean's types with Ω = Prop, T63) and in the interval I.

  * OP1: an interval: 0, 1, 0 ≠ 1, connections ∧, ∨ with the endpoint laws,
    optional reversal ~ (dropping ~ is the directed corollary (5)).
  * OP2: cofibrant propositions Φ ⊆ Ω containing i = 0, i = 1, closed
    under ∨, ∧ and ∀ over I.
  * Paths A a b := maps I → A with endpoints; reflexivity, reversal (from ~),
    the connection squares, maps of types act on paths (ap) — the A = A
    chain of T60 seen through I.
  * Example: Prop with ∧/∨ is an interval in Ω with 0 ≠ 1 (Lean side);
    Cubical Agda's built-in I satisfies the connection laws definitionally
    (work/agda/Interval.agda).  Composition, fibrations, Glue, universe and
    HITs are the next slices (OP3–OP8).

  Lean 4 core only, hand-written proofs, no axioms.
-/

namespace Found

namespace OP

structure Interval where
  I : Type
  i0 : I
  i1 : I
  ne : i0 ≠ i1
  meet : I → I → I
  join : I → I → I
  meet_i0 : ∀ i, meet i i0 = i0
  meet_i1 : ∀ i, meet i i1 = i
  i0_meet : ∀ i, meet i0 i = i0
  i1_meet : ∀ i, meet i1 i = i
  join_i0 : ∀ i, join i i0 = i
  join_i1 : ∀ i, join i i1 = i1
  i0_join : ∀ i, join i0 i = i
  i1_join : ∀ i, join i1 i = i1

/-- a reversal (symmetric interval); its absence gives the directed case -/
structure Reversal (J : Interval) where
  rev : J.I → J.I
  rev_i0 : rev J.i0 = J.i1
  rev_i1 : rev J.i1 = J.i0

structure Cof (J : Interval) where
  isCof : Prop → Prop
  eq0 : ∀ i, isCof (i = J.i0)
  eq1 : ∀ i, isCof (i = J.i1)
  or : ∀ {p q}, isCof p → isCof q → isCof (p ∨ q)
  and : ∀ {p q}, isCof p → isCof q → isCof (p ∧ q)
  all : ∀ {φ : J.I → Prop}, (∀ i, isCof (φ i)) → isCof (∀ i, φ i)

section Paths
variable (J : Interval)

structure Path (A : Type) (a b : A) where
  p : J.I → A
  src : p J.i0 = a
  tgt : p J.i1 = b

def refl' {A : Type} (a : A) : Path J A a a := ⟨fun _ => a, rfl, rfl⟩

def revPath (R : Reversal J) {A : Type} {a b : A} (q : Path J A a b) : Path J A b a :=
  ⟨fun i => q.p (R.rev i), (congrArg q.p R.rev_i0).trans q.tgt, (congrArg q.p R.rev_i1).trans q.src⟩

def apP {A B : Type} (f : A → B) {a b : A} (q : Path J A a b) : Path J B (f a) (f b) :=
  ⟨fun i => f (q.p i), congrArg f q.src, congrArg f q.tgt⟩

/-- the connection square: q(i ∧ j) is a path from refl a to q -/
def connMeet {A : Type} {a b : A} (q : Path J A a b) (i : J.I) : Path J A a (q.p i) :=
  ⟨fun j => q.p (J.meet i j), (congrArg q.p (J.meet_i0 i)).trans q.src, congrArg q.p (J.meet_i1 i)⟩

/-- and q(i ∨ j) is a path from q to refl b -/
def connJoin {A : Type} {a b : A} (q : Path J A a b) (i : J.I) : Path J A (q.p i) b :=
  ⟨fun j => q.p (J.join i j), congrArg q.p (J.join_i0 i), (congrArg q.p (J.join_i1 i)).trans q.tgt⟩

/-- every Lean equality gives a path (the A = A chain is inside the interval paths) -/
def ofEq {A : Type} {a b : A} (e : a = b) : Path J A a b := by
  cases e
  exact refl' J a

/-- conversely, a path whose underlying map is constant up to `=` is an equality;
  in general paths are finer than `=` (that is what the interval adds) -/
theorem eq_of_const {A : Type} {a b : A} (q : Path J A a b) (h : ∀ i, q.p i = q.p J.i0) : a = b :=
  q.src.symm.trans ((h J.i1).symm.trans q.tgt)

end Paths

/-! ## Example: Prop as an interval in Ω -/

theorem false_ne_true : (False : Prop) ≠ True := fun e => e ▸ trivial

/-- Prop with ∧, ∨ satisfies the interval laws up to ↔; as equalities they
  need propext, so the Lean-side example is stated up to ↔ (the internal
  equality of Ω) -/
theorem prop_interval_laws (i : Prop) :
    ((i ∧ False) ↔ False) ∧ ((i ∧ True) ↔ i) ∧ ((i ∨ False) ↔ i) ∧ ((i ∨ True) ↔ True) :=
  ⟨⟨fun h => h.2, fun h => h.elim⟩, ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩,
   ⟨fun h => h.elim id False.elim, Or.inl⟩, ⟨fun _ => trivial, fun _ => Or.inr trivial⟩⟩

/-- a free interval: the de Morgan-free bounded lattice terms on one variable
  collapse to {0, 1, x}; here the two-point interval with i0 ≠ i1 -/
inductive Two where
  | o : Two
  | l : Two

def Two.meet : Two → Two → Two
  | .o, .o => .o
  | .o, .l => .o
  | .l, .o => .o
  | .l, .l => .l

def Two.join : Two → Two → Two
  | .o, .o => .o
  | .o, .l => .l
  | .l, .o => .l
  | .l, .l => .l

def two : Interval where
  I := Two
  i0 := .o
  i1 := .l
  ne := fun e => Two.noConfusion e
  meet := Two.meet
  join := Two.join
  meet_i0 i := by cases i <;> rfl
  meet_i1 i := by cases i <;> rfl
  i0_meet i := by cases i <;> rfl
  i1_meet i := by cases i <;> rfl
  join_i0 i := by cases i <;> rfl
  join_i1 i := by cases i <;> rfl
  i0_join i := by cases i <;> rfl
  i1_join i := by cases i <;> rfl

def twoRev : Reversal two := ⟨fun i => match i with | .o => .l | .l => .o, rfl, rfl⟩

/-- the two-point interval is not connected: it has a non-constant map to Two,
  so it cannot carry composition for all fibrations; connectedness is the
  OP axiom that rules out discrete intervals (it holds for Cubical Agda's I) -/
theorem two_not_connected : ¬ ∀ f : two.I → Two, f two.i0 = f two.i1 :=
  fun h => Two.noConfusion (h (fun i => i))

end OP

end Found

#print axioms Found.OP.revPath
#print axioms Found.OP.apP
#print axioms Found.OP.connMeet
#print axioms Found.OP.connJoin
#print axioms Found.OP.ofEq
#print axioms Found.OP.eq_of_const
#print axioms Found.OP.false_ne_true
#print axioms Found.OP.prop_interval_laws
#print axioms Found.OP.two
#print axioms Found.OP.twoRev
#print axioms Found.OP.two_not_connected
