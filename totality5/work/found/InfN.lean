/-
  T196. found/InfN — (∞,n)-categories as a point, at the definition level:
  globular sets (cells of every dimension with source/target satisfying the
  globular identities) are the shape parameter; (∞,n) means cells above
  dimension n are invertible.
  * Every type A gives a globular set by iterated identity types
    (cells: x, then (x, y, x = y), …): the ∞-groupoid of a type, an
    (∞,0)-category; the globular identities hold.
  * In the CIC point all higher cells collapse: any two cells with the same
    boundary are equal (proof irrelevance) — CIC types are 0-truncated; the
    non-truncated version is Cubical Agda's (work/agda/Univalence.agda).
  Complicial sets, Θₙ-spaces and comparison theorems are cited.

  Lean 4 core only, hand-written proofs, no axioms.
  CIC dependence: proof irrelevance (collapse).
-/

namespace Found

namespace InfN

universe u

structure Glob where
  C : Nat → Type u
  s : (k : Nat) → C (k + 1) → C k
  t : (k : Nat) → C (k + 1) → C k
  glob_s : ∀ k (x : C (k + 2)), s k (s (k + 1) x) = s k (t (k + 1) x)
  glob_t : ∀ k (x : C (k + 2)), t k (s (k + 1) x) = t k (t (k + 1) x)

/-- iterated identity cells of a type -/
def Cell (A : Type u) : Nat → Type u
  | 0 => A
  | k + 1 => (x : Cell A k) × (y : Cell A k) × PLift (x = y)

def src (A : Type u) (k : Nat) (c : Cell A (k + 1)) : Cell A k := c.1
def tgt (A : Type u) (k : Nat) (c : Cell A (k + 1)) : Cell A k := c.2.1

theorem bnd_eq (A : Type u) (k : Nat) (c : Cell A (k + 1)) : src A k c = tgt A k c := c.2.2.down

/-- the ∞-groupoid of a type -/
def ofType (A : Type u) : Glob.{u} where
  C := Cell A
  s := src A
  t := tgt A
  glob_s k x := congrArg (src A k) (bnd_eq A (k + 1) x)
  glob_t k x := congrArg (tgt A k) (bnd_eq A (k + 1) x)

/-- every cell has an inverse cell (groupoid: (∞,0)) -/
def inv (A : Type u) (k : Nat) (c : Cell A (k + 1)) : Cell A (k + 1) :=
  ⟨c.2.1, c.1, ⟨c.2.2.down.symm⟩⟩

theorem inv_bnd (A : Type u) (k : Nat) (c : Cell A (k + 1)) :
    src A k (inv A k c) = tgt A k c ∧ tgt A k (inv A k c) = src A k c := ⟨rfl, rfl⟩

/-- CIC collapse: cells with the same boundary are equal -/
theorem collapse (A : Type u) (k : Nat) (c d : Cell A (k + 1))
    (hs : src A k c = src A k d) (ht : tgt A k c = tgt A k d) : c = d :=
  match c, d with
  | ⟨x, y, ⟨_⟩⟩, ⟨x', y', ⟨_⟩⟩ => by
    cases hs
    cases ht
    rfl

end InfN

end Found

#print axioms Found.InfN.ofType
#print axioms Found.InfN.inv_bnd
#print axioms Found.InfN.collapse
#print axioms Found.InfN.bnd_eq
