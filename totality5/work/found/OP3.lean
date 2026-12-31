/-
  T127 (core, slice OP3). found/OP3 — composition structures and
  fibrations over an interval (Orton–Pitts), in the reading of a topos in
  Lean's types (OP1–OP2).  The one topos fact used beyond OP1–OP2 is a
  hypothesis (a field of OrRec), never a Lean axiom: partial elements on
  two propositions that agree on the overlap glue to a partial element on
  the disjunction (unique choice for ∨, true in every topos).
  * Comp A: composition for a line of types A : I → Type: a partial path on
    a cofibrant φ and a start extending it give an end extending it.
  * Fib A: fibration structure on a family over Γ (composition along every
    path of Γ); stable under reindexing.
  * transport along a fibration (φ = (i0 = i1), empty), and the filler of
    a composition problem, built from composition along the connection
    i ↦ i ∧ j: it starts at the given start and extends the partial path.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.OrtonPitts

namespace Found

namespace OP

/-- gluing partial elements along a disjunction -/
structure OrRec where
  glue : ∀ {φ ψ : Prop} {A : Type} (f : φ → A) (g : ψ → A), (∀ h h', f h = g h') → (φ ∨ ψ) → A
  glue_l : ∀ {φ ψ : Prop} {A : Type} (f : φ → A) (g : ψ → A) (e : ∀ h h', f h = g h') (h : φ),
    glue f g e (.inl h) = f h
  glue_r : ∀ {φ ψ : Prop} {A : Type} (f : φ → A) (g : ψ → A) (e : ∀ h h', f h = g h') (h : ψ),
    glue f g e (.inr h) = g h

/-- transport along an equality of types -/
def castT {X Y : Type} (e : X = Y) (x : X) : Y := e ▸ x

theorem castT_rfl {X : Type} (x : X) : castT rfl x = x := rfl

theorem castT_trans {X Y Z : Type} (e : X = Y) (e' : Y = Z) (x : X) :
    castT e' (castT e x) = castT (e.trans e') x := by
  cases e; cases e'; rfl

theorem castT_back {X Y : Type} (e : X = Y) (x : X) : castT e.symm (castT e x) = x := by
  cases e; rfl

theorem castT_self {X : Type} (e : X = X) (x : X) : castT e x = x := by
  cases e; rfl

/-- a dependent function commutes with transport along equal arguments -/
theorem castT_app {α : Type} {B : α → Type} (f : (a : α) → B a) {a b : α} (e : a = b) :
    castT (congrArg B e) (f a) = f b := by
  cases e; rfl

section comp

variable (J : Interval) (C : Cof J)

/-- composition for a line of types -/
structure Comp (A : J.I → Type) where
  c : (φ : Prop) → C.isCof φ → (u : (i : J.I) → φ → A i) → (a0 : A J.i0) → (∀ h, u J.i0 h = a0) → A J.i1
  ext : ∀ φ hφ u a0 hu (h : φ), c φ hφ u a0 hu = u J.i1 h

/-- fibration structure on a family over Γ -/
def Fib {Γ : Type} (A : Γ → Type) : Type := (p : J.I → Γ) → Comp J C (fun i => A (p i))

/-- fibrations are stable under reindexing -/
def fibReindex {Γ Δ : Type} (f : Δ → Γ) {A : Γ → Type} (F : Fib J C A) : Fib J C (fun d => A (f d)) :=
  fun p => F (fun i => f (p i))

/-- the empty cofibrant proposition i0 = i1 -/
theorem cof_empty : C.isCof (J.i0 = J.i1) := C.eq1 J.i0

/-- transport along a line with composition -/
def transp {A : J.I → Type} (F : Comp J C A) (a0 : A J.i0) : A J.i1 :=
  F.c (J.i0 = J.i1) (cof_empty J C) (fun _ h => absurd h J.ne) a0 (fun h => absurd h J.ne)

variable {J C}

/-- reindexing a partial element along an equality of points -/
theorem pe_move {Γ : Type} {A : Γ → Type} {φ : Prop} (u : (x : Γ) → φ → A x) {x y : Γ} (e : x = y) (h : φ) :
    u y h = castT (congrArg A e) (u x h) := by
  cases e; rfl

end comp

section fill

variable {J : Interval} {C : Cof J} (O : OrRec)

/-- the start of the connection line, transported -/
def startAt {Γ : Type} {A : Γ → Type} (p : J.I → Γ) (j : J.I) (a0 : A (p J.i0)) : A (p (J.meet J.i0 j)) :=
  castT (congrArg (fun i => A (p i)) (J.i0_meet j).symm) a0

/-- the partial element of the filling problem on φ ∨ (j = i0) -/
def fillPE {Γ : Type} {A : Γ → Type} (p : J.I → Γ) (j : J.I) (φ : Prop) (u : (i : J.I) → φ → A (p i))
    (a0 : A (p J.i0)) (hu : ∀ h, u J.i0 h = a0) (i : J.I) : (φ ∨ j = J.i0) → A (p (J.meet i j)) :=
  O.glue (fun h => u (J.meet i j) h)
    (fun ej => castT (congrArg (fun t => A (p t)) ((congrArg (J.meet i) ej).trans (J.meet_i0 i)).symm) a0)
    (fun h ej => by
      rw [pe_move (A := fun t => A (p t)) u ((congrArg (J.meet i) ej).trans (J.meet_i0 i)).symm h, hu h])

/-- the filler: composition along i ↦ p (i ∧ j) with the extra face j = i0 -/
def fill {Γ : Type} {A : Γ → Type} (F : Fib J C A) (p : J.I → Γ) (φ : Prop) (hφ : C.isCof φ)
    (u : (i : J.I) → φ → A (p i)) (a0 : A (p J.i0)) (hu : ∀ h, u J.i0 h = a0) (j : J.I) : A (p j) :=
  castT (congrArg (fun t => A (p t)) (J.i1_meet j))
    ((F (fun i => p (J.meet i j))).c (φ ∨ j = J.i0) (C.or hφ (C.eq0 j)) (fillPE O p j φ u a0 hu)
      (startAt p j a0)
      (fun h => by
        show fillPE O p j φ u a0 hu J.i0 h = startAt p j a0
        unfold fillPE startAt
        cases h with
        | inl h1 => rw [O.glue_l _ _ _ h1, pe_move (A := fun t => A (p t)) u (J.i0_meet j).symm h1, hu h1]
        | inr h2 => rw [O.glue_r _ _ _ h2]))

/-- the filler extends the partial path -/
theorem fill_ext {Γ : Type} {A : Γ → Type} (F : Fib J C A) (p : J.I → Γ) (φ : Prop) (hφ : C.isCof φ)
    (u : (i : J.I) → φ → A (p i)) (a0 : A (p J.i0)) (hu : ∀ h, u J.i0 h = a0) (j : J.I) (h : φ) :
    fill O F p φ hφ u a0 hu j = u j h := by
  unfold fill
  rw [(F (fun i => p (J.meet i j))).ext _ _ _ _ _ (.inl h), fillPE, O.glue_l _ _ _ h]
  exact (pe_move (A := fun t => A (p t)) u (J.i1_meet j) h).symm

/-- the filler starts at the start -/
theorem fill_start {Γ : Type} {A : Γ → Type} (F : Fib J C A) (p : J.I → Γ) (φ : Prop) (hφ : C.isCof φ)
    (u : (i : J.I) → φ → A (p i)) (a0 : A (p J.i0)) (hu : ∀ h, u J.i0 h = a0) :
    fill O F p φ hφ u a0 hu J.i0 = a0 := by
  unfold fill
  rw [(F (fun i => p (J.meet i J.i0))).ext _ _ _ _ _ (.inr rfl), fillPE, O.glue_r _ _ _ rfl, castT_trans]
  exact castT_self _ a0

end fill

end OP

end Found

#print axioms Found.OP.castT_trans
#print axioms Found.OP.fibReindex
#print axioms Found.OP.transp
#print axioms Found.OP.pe_move
#print axioms Found.OP.fill
#print axioms Found.OP.fill_ext
#print axioms Found.OP.fill_start
#print axioms Found.OP.castT_rfl
#print axioms Found.OP.castT_back
#print axioms Found.OP.castT_self
#print axioms Found.OP.castT_app
#print axioms Found.OP.cof_empty
