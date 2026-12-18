/-
  hodge/CauchyFold.lean — HODGE goal HC-T3c0 (Cauchy tools for complex numbers): a finite sum (a fold with gadd,
  the shape of the Riemann sum rsumS of stmt/hodgef/Simplex at a fixed grid size) of complex Cauchy numbers is
  Cauchy, and so is a product of a constant with a Cauchy number.
    cauchy_fold    s0 Cauchy, every f x Cauchy  gives  n => fold of gadd over l from s0 n Cauchy
    cauchy_cmul    c constant, z Cauchy  gives  n => c z(n) Cauchy
  Lean 4 core plus hodge/CauchyOps, hodge/P1OctPt. Proofs by hand.
-/
import hodge.CauchyOps
import hodge.P1OctPt

namespace CauchyFold
open Open.HodgeF LibRat Open.RQ

/-- **Folds of gadd over Cauchy terms are Cauchy.** -/
theorem cauchy_fold {α : Type} (f : α → CR) : ∀ (l : List α) (s0 : CR), CauchyC s0 →
    (∀ x, x ∈ l → CauchyC (f x)) → CauchyC (fun n => l.foldl (fun s x => gadd s (f x n)) (s0 n))
  | [], _, h0, _ => h0
  | x :: l, s0, h0, hf =>
    cauchy_fold f l (fun n => gadd (s0 n) (f x n))
      (CauchyOps.cauchy_gadd s0 (f x) h0 (hf x (List.Mem.head _)))
      (fun y hy => hf y (List.Mem.tail _ hy))

/-- **A constant times a Cauchy number is Cauchy.** -/
theorem cauchy_cmul (c : GQ) (z : CR) (hz : CauchyC z) : CauchyC (fun n => gmul c (z n)) :=
  CauchyOps.cauchy_gmul (fun _ => c) z (P1OctPt.cauchy_cst c) hz

end CauchyFold

#print axioms CauchyFold.cauchy_fold
#print axioms CauchyFold.cauchy_cmul
