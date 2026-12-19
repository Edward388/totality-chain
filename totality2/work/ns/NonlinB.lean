/-
  ns/NonlinB.lean — T37 goal G795cnB-S4e2a (the Galerkin nonlinearity as a bilinear form, componentwise bound):
      B(u, v)_k = - P_k sum_{p in box, k - p in box} i (k - p) . u_p  v_{k-p},     N(u) = B(u, u),
  and if |u_p| <= Lu_p, |v_q| <= Lv_q componentwise with Lv >= 0 and |k|^2 /= 0, then
      |B(u, v)_k| <= 4 sum_{p in box} 2 |k - p|_1 Lu_p Lv_{k-p}       (componentwise).
  The same proof as ns/NonlinBd with the two arguments kept apart; used for the difference
  N(u) - N(v) = B(u - v, u) + B(v, u - v) in the Picard iteration of the implicit step.
    nonlinB      the bilinear form
    nonlin_eq    N(u) = B(u, u)
    vbd_tri2     one triad term
    triB2        the bound of one triad term
    vbd_nonlinB  the statement
  Lean 4 core plus ns/NonlinBd. Proofs by hand.
-/
import ns.NonlinBd

namespace NonlinB
open LibRat LibRing GalerkinQ BdLip CxBd VsumBd ProjBd

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- The bilinear form of the Galerkin nonlinearity. -/
def nonlinB (R : Nat) (u v : K3 → V) (k : K3) : V :=
  vneg (proj k (vsum (box R) (fun p =>
    if inBox R (ksub k p) then vcm (cI (kdot (ksub k p) (u p))) (v (ksub k p)) else vz)))

theorem nonlin_eq (R : Nat) (u : K3 → V) (k : K3) : nonlin R u k = nonlinB R u u k := rfl

theorem vbd_tri2 (R : Nat) (u v : K3 → V) (k p : K3) (Lp Lq : Q) (hp : VBd (u p) Lp) (hq : VBd (v (ksub k p)) Lq)
    (hLq : ratPos.nn Lq) :
    VBd (if inBox R (ksub k p) then vcm (cI (kdot (ksub k p) (u p))) (v (ksub k p)) else vz)
      (A (M (A (A (M (qAbs (ksub k p).1) Lp) (M (qAbs (ksub k p).2.1) Lp)) (M (qAbs (ksub k p).2.2) Lp)) Lq)
        (M (A (A (M (qAbs (ksub k p).1) Lp) (M (qAbs (ksub k p).2.1) Lp)) (M (qAbs (ksub k p).2.2) Lp)) Lq)) := by
  have hv := vbd_cm _ _ _ _ (cbd_cI _ _ (cbd_kdot (ksub k p) (u p) Lp hp)) hq
  cases inBox R (ksub k p) with
  | true => exact hv
  | false =>
    have hK := bd_nn _ _ (cbd_kdot (ksub k p) (u p) Lp hp).1
    exact vbd_zero _ (ratPos.nn_add _ _ (ratPos.nn_mul _ _ hK hLq) (ratPos.nn_mul _ _ hK hLq))

/-- The bound of the triad term at p: 2 |q|_1 Lu_p Lv_q, q = k - p. -/
def triB2 (Lu Lv : K3 → Q) (k p : K3) : Q :=
  A (M (A (A (M (qAbs (ksub k p).1) (Lu p)) (M (qAbs (ksub k p).2.1) (Lu p))) (M (qAbs (ksub k p).2.2) (Lu p)))
      (Lv (ksub k p)))
    (M (A (A (M (qAbs (ksub k p).1) (Lu p)) (M (qAbs (ksub k p).2.1) (Lu p))) (M (qAbs (ksub k p).2.2) (Lu p)))
      (Lv (ksub k p)))

/-- **One mode of the bilinear form is bounded by 4 times the sum of the triad bounds.** -/
theorem vbd_nonlinB (R : Nat) (u v : K3 → V) (Lu Lv : K3 → Q) (hu : ∀ p, VBd (u p) (Lu p))
    (hv : ∀ p, VBd (v p) (Lv p)) (hL : ∀ p, ratPos.nn (Lv p)) (k : K3) (hk : k2 k ≠ zeroQ) :
    VBd (nonlinB R u v k)
      (M ratR.one (A (qsum (box R) (triB2 Lu Lv k)) (A (A (qsum (box R) (triB2 Lu Lv k))
        (qsum (box R) (triB2 Lu Lv k))) (qsum (box R) (triB2 Lu Lv k))))) := by
  have hs := vbd_vsum (box R) (fun p =>
      if inBox R (ksub k p) then vcm (cI (kdot (ksub k p) (u p))) (v (ksub k p)) else vz) (triB2 Lu Lv k)
    (fun p _ => vbd_tri2 R u v k p (Lu p) (Lv (ksub k p)) (hu p) (hv (ksub k p)) (hL (ksub k p)))
  have hp := vbd_proj k hk _ _ hs
  have hn : Bd (negQ oneQ) ratR.one :=
    ⟨nn_eq _ (A ratR.one ratR.one) (by show A ratR.one (N (N ratR.one)) = A ratR.one ratR.one; lib_ring)
       (ratPos.nn_add _ _ ex_one_nn ex_one_nn),
     nn_eq _ ratR.zero (by show A ratR.one (N ratR.one) = ratR.zero; lib_ring) ratPos.nn_zero⟩
  exact vbd_sc _ _ _ _ hn hp

end NonlinB

#print axioms NonlinB.nonlinB
#print axioms NonlinB.nonlin_eq
#print axioms NonlinB.vbd_tri2
#print axioms NonlinB.triB2
#print axioms NonlinB.vbd_nonlinB
