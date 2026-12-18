/-
  hodge/GSumBnd.lean — HODGE goal HC-T3d (bounding tool): two-sided bounds -e <= x <= e on the real and imaginary
  parts of complex rationals add up along a fold of gadd; with every term of a list bounded by b and the start
  bounded by e, the fold is bounded by e + |l| b. Used for the boundary band of the refinement comparison of
  Riemann sums (stmt/hodgef/Simplex.rsumS).
    B2          the two-sided bound -e <= x <= e
    b2_add      bounds add
    b2_zero     0 is bounded by 0
    bnd_step    e + |l| b as a fold
    fold_b2     the statement, real and imaginary parts
  Lean 4 core plus stmt/hodgef/Simplex, lib/RatField. Proofs by hand.
-/
import stmt.hodgef.Simplex
import lib.RatField

namespace GSumBnd
open Open.HodgeF LibRat Open.RQ LibRing

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- The two-sided bound -e <= x <= e. -/
def B2 (e x : Q) : Prop := ratPos.nn (A e (N x)) ∧ ratPos.nn (A e x)

theorem nn_eq {a b : Q} (e : a = b) (h : ratPos.nn b) : ratPos.nn a := by
  rw [e]
  exact h

/-- **Bounds add.** -/
theorem b2_add (e f x y : Q) (hx : B2 e x) (hy : B2 f y) : B2 (A e f) (A x y) :=
  ⟨nn_eq (by lib_ring) (ratPos.nn_add _ _ hx.1 hy.1), nn_eq (by lib_ring) (ratPos.nn_add _ _ hx.2 hy.2)⟩

theorem b2_zero : B2 ratR.zero ratR.zero :=
  ⟨nn_eq (by lib_ring) ratPos.nn_zero, nn_eq (by lib_ring) ratPos.nn_zero⟩

/-- The bound e + |l| b, as a fold. -/
def bnd {α : Type} (b : Q) (e : Q) : List α → Q
  | [] => e
  | _ :: l => bnd b (A e b) l

/-- **Fold of gadd: componentwise bounds.** -/
theorem fold_b2 {α : Type} (f : α → GQ) (b : Q) (hf : ∀ c, B2 b (f c).1 ∧ B2 b (f c).2) :
    ∀ (l : List α) (acc : GQ) (e : Q), B2 e acc.1 → B2 e acc.2 →
      B2 (bnd b e l) (l.foldl (fun s c => gadd s (f c)) acc).1 ∧
      B2 (bnd b e l) (l.foldl (fun s c => gadd s (f c)) acc).2
  | [], _, _, h1, h2 => ⟨h1, h2⟩
  | c :: l, acc, e, h1, h2 =>
    fold_b2 f b hf l (gadd acc (f c)) (A e b) (b2_add _ _ _ _ h1 (hf c).1) (b2_add _ _ _ _ h2 (hf c).2)

/-- The bound fold equals e + |l| b. -/
theorem bnd_eq {α : Type} (b : Q) : ∀ (l : List α) (e : Q), bnd b e l = A e (M (castN ratR l.length) b)
  | [], e => by
    show e = A e (M ratR.zero b)
    lib_ring
  | _ :: l, e => by
    show bnd b (A e b) l = A e (M (ratR.add ratR.one (castN ratR l.length)) b)
    rw [bnd_eq b l (A e b)]
    lib_ring

end GSumBnd

#print axioms GSumBnd.B2
#print axioms GSumBnd.nn_eq
#print axioms GSumBnd.b2_add
#print axioms GSumBnd.b2_zero
#print axioms GSumBnd.bnd
#print axioms GSumBnd.fold_b2
#print axioms GSumBnd.bnd_eq
