/-
  T185 (Fagin: NP = ESO), part 1. found/Fg1 — finite relational
  structures with universe {0, …, n-1} and relations given as Boolean
  functions on argument lists; first-order formulas (de Bruijn variables)
  and their satisfaction; existential second-order sentences (expansions by
  new relations); isomorphisms and isomorphism-closed classes.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Gt88

namespace Found

namespace Fg

open Gt

/-- a finite structure with m relation symbols -/
structure FStr where
  n : Nat
  rel : Nat → List Nat → Bool

/-- first-order formulas over relation symbols -/
inductive FFm : Type where
  | rel (i : Nat) (args : List Nat) : FFm
  | eq (a b : Nat) : FFm
  | neg : FFm → FFm
  | conj : FFm → FFm → FFm
  | disj : FFm → FFm → FFm
  | ex : FFm → FFm
  | all : FFm → FFm

def consV (v : Nat → Nat) (x : Nat) : Nat → Nat
  | 0 => x
  | k + 1 => v k

/-- satisfaction -/
def Sat (A : FStr) : (Nat → Nat) → FFm → Prop
  | v, .rel i args => A.rel i (lmapG v args) = true
  | v, .eq a b => v a = v b
  | v, .neg φ => ¬ Sat A v φ
  | v, .conj φ ψ => Sat A v φ ∧ Sat A v ψ
  | v, .disj φ ψ => Sat A v φ ∨ Sat A v ψ
  | v, .ex φ => ∃ x, x < A.n ∧ Sat A (consV v x) φ
  | v, .all φ => ∀ x, x < A.n → Sat A (consV v x) φ

/-- expansion of A (with m relations) by new relations S (indices ≥ m) -/
def expand (A : FStr) (m : Nat) (S : Nat → List Nat → Bool) : FStr where
  n := A.n
  rel i := match Nat.decLt i m with
    | isTrue _ => A.rel i
    | isFalse _ => S (subN i m)

/-- an existential second-order sentence ∃S̄ φ over m base relations (φ closed) -/
def ESO (m : Nat) (φ : FFm) (A : FStr) : Prop :=
  ∃ S : Nat → List Nat → Bool, Sat (expand A m S) (fun _ => 0) φ

/-- an isomorphism of finite structures on the first m relations (arities ar) -/
structure FIsoS (m : Nat) (A B : FStr) where
  f : Nat → Nat
  g : Nat → Nat
  f_lt : ∀ x, x < A.n → f x < B.n
  g_lt : ∀ y, y < B.n → g y < A.n
  gf : ∀ x, x < A.n → g (f x) = x
  fg : ∀ y, y < B.n → f (g y) = y
  rel_pres : ∀ i, i < m → ∀ args, AllLtG A.n args → B.rel i (lmapG f args) = A.rel i args

def IsoClosed (m : Nat) (Kl : FStr → Prop) : Prop := ∀ A B, FIsoS m A B → Kl A → Kl B

end Fg

end Found

#print axioms Found.Fg.Sat
#print axioms Found.Fg.ESO
