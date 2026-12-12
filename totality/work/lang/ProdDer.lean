/-
  lang/ProdDer — values of a product of polynomials and of its derivative at a root of one factor (LGL P2d-0, T4,
  separability of the shifted norm, evaluation form). Over a commutative ring with a zero test, for
  P_0, …, P_(n−1) ∈ L[x] and a point x:
      (Π P_k)(x) = Π P_k(x),                                                                     (prod_ev)
      P_k(x) = 0, P_k'(x) a unit, P_k'(x) for k' ≠ k units  ⇒  (Π P_k)'(x) is a unit,            (prod_der)
  and a Vandermonde determinant with all differences x_k − x_i (i < k < t) units is a unit (vand_diff).
    prod_ev, prodT_zero, prod_der_val, prod_der, vand_diff
  Lean 4 core plus lang/SplitLast, lang/DerMul, lang/ShiftProd; proofs by hand (lib_ring), no axioms.
-/
import lang.SplitLast
import lang.DerMul
import lang.ShiftProd

namespace ProdDer

open DetChain DetN
open LibPoly (ev)
open Found.Mot58 (mulR)
open Found.Mot60 (ZTest PolT mk polRing ext_mk)
open HenselPoly (derivP)
open MulMat (colsF)
open NormDvd (pw)
open NormProd (prodT)
open SplitUnit (Unit unit_mul prodE_unit diag_unit)
open VandN (NP np_ev vand_det)

section
variable {R : Type} (K : CRing R) (Z : ZTest K)

/-- **the value of a product is the product of the values.** -/
theorem prod_ev (x : R) : ∀ (n : Nat) (P : Nat → PolT K Z),
    ev K (prodT (polRing K Z) n P).1 x = prodT K n (fun k => ev K (P k).1 x)
  | 0, _ => by
    show ev K (mk K Z [K.one]).1 x = K.one
    rw [RootScale.ev_ext K x _ _ (ext_mk K Z _)]
    show K.add K.one (K.mul x K.zero) = K.one
    lib_ring
  | n + 1, P => by
    show ev K (mk K Z (mulR K (P 0).1 (prodT (polRing K Z) n (fun k => P (k + 1))).1)).1 x
      = K.mul (ev K (P 0).1 x) (prodT K n (fun k => ev K (P (k + 1)).1 x))
    rw [RootScale.ev_ext K x _ _ (ext_mk K Z _), RootScale.ev_mulR, prod_ev x n (fun k => P (k + 1))]

/-- a product with a zero factor is zero. -/
theorem prodT_zero : ∀ (n : Nat) (c : Nat → R) (k : Nat), k < n → c k = K.zero → prodT K n c = K.zero
  | 0, _, _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | n + 1, c, 0, _, h => by
    show K.mul (c 0) (prodT K n (fun r => c (r + 1))) = K.zero
    rw [h]
    lib_ring
  | n + 1, c, k + 1, hk, h => by
    show K.mul (c 0) (prodT K n (fun r => c (r + 1))) = K.zero
    rw [prodT_zero n (fun r => c (r + 1)) k (Nat.lt_of_succ_lt_succ hk) h]
    exact mul_zero K _

/-- the product rule for P_0 · (P_1 ⋯ P_n). -/
theorem prod_der_val (x : R) (n : Nat) (P : Nat → PolT K Z) :
    ev K (derivP K (prodT (polRing K Z) (n + 1) P).1) x
      = K.add (K.mul (ev K (derivP K (P 0).1) x) (ev K (prodT (polRing K Z) n (fun k => P (k + 1))).1 x))
          (K.mul (ev K (P 0).1 x) (ev K (derivP K (prodT (polRing K Z) n (fun k => P (k + 1))).1) x)) := by
  show ev K (derivP K (mk K Z (mulR K (P 0).1 (prodT (polRing K Z) n (fun k => P (k + 1))).1)).1) x = _
  rw [DerivEv.der_ext K x _ _ (ext_mk K Z _), ← SplitLast.mulP_eq, DerMul.der_mulP]

/-- **at a simple root of one factor, with the other factors units there, the derivative of the product is a
unit.** -/
theorem prod_der (x : R) : ∀ (n : Nat) (P : Nat → PolT K Z) (k : Nat), k < n →
    ev K (P k).1 x = K.zero → Unit K (ev K (derivP K (P k).1) x) →
    (∀ k', k' < n → k' ≠ k → Unit K (ev K (P k').1 x)) →
    Unit K (ev K (derivP K (prodT (polRing K Z) n P).1) x)
  | 0, _, _, hk, _, _, _ => absurd hk (Nat.not_lt_zero _)
  | n + 1, P, 0, _, h0, hd, hu => by
    rw [prod_der_val K Z x n P, h0, prod_ev K Z x n (fun k => P (k + 1))]
    have e : K.add (K.mul (ev K (derivP K (P 0).1) x) (prodT K n (fun k => ev K (P (k + 1)).1 x)))
        (K.mul K.zero (ev K (derivP K (prodT (polRing K Z) n (fun k => P (k + 1))).1) x))
        = K.mul (ev K (derivP K (P 0).1) x) (prodT K n (fun k => ev K (P (k + 1)).1 x)) := by lib_ring
    rw [e]
    exact unit_mul K _ _ hd (ShiftProd.prodT_unit K n _ (fun i hi =>
      hu (i + 1) (Nat.succ_lt_succ hi) (fun e0 => Nat.noConfusion e0)))
  | n + 1, P, k + 1, hk, h0, hd, hu => by
    have hz : ev K (prodT (polRing K Z) n (fun k => P (k + 1))).1 x = K.zero := by
      rw [prod_ev K Z x n (fun k => P (k + 1))]
      exact prodT_zero K n _ k (Nat.lt_of_succ_lt_succ hk) h0
    rw [prod_der_val K Z x n P, hz]
    have e : K.add (K.mul (ev K (derivP K (P 0).1) x) K.zero)
        (K.mul (ev K (P 0).1 x) (ev K (derivP K (prodT (polRing K Z) n (fun k => P (k + 1))).1) x))
        = K.mul (ev K (P 0).1 x) (ev K (derivP K (prodT (polRing K Z) n (fun k => P (k + 1))).1) x) := by lib_ring
    rw [e]
    exact unit_mul K _ _ (hu 0 (Nat.zero_lt_succ n) (fun e0 => Nat.noConfusion e0))
      (prod_der x n (fun k => P (k + 1)) k (Nat.lt_of_succ_lt_succ hk) h0 hd (fun k' hk' hne =>
        hu (k' + 1) (Nat.succ_lt_succ hk') (fun e1 => hne (Nat.succ.inj e1))))
end

/-- **a Vandermonde determinant with unit differences is a unit.** -/
theorem vand_diff {R : Type} (K : CRing R) (t : Nat) (x : Nat → R)
    (h : ∀ i k, i < k → k < t → Unit K (K.add (x k) (K.neg (x i)))) :
    Unit K (det K t (colsF (fun k j => pw K (x k) j) t)) := by
  rw [vand_det]
  exact diag_unit K t _ (fun l hl => by
    show Unit K (ev K (NP K x l) (x l))
    rw [np_ev]
    exact prodE_unit K x l l (fun i hi => h i l hi hl))

end ProdDer

#print axioms ProdDer.prod_ev
#print axioms ProdDer.prodT_zero
#print axioms ProdDer.prod_der_val
#print axioms ProdDer.prod_der
#print axioms ProdDer.vand_diff
