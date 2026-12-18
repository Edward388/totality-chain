/-
  ns/CNEnergyBox.lean — T37 goal G795cnB-E (the energy step of an approximate Crank-Nicolson step, summed over the
  box): for a, a' with the midpoint m = (a + a')/2 real and divergence free (all k), nu, h, c >= 0, and the
  residual r = cnRes R nu h a a' (stmt/NSCNR), with E, E', Q the box sums of |a|^2, |a'|^2, |r|^2:
      2c E' <= 2c E + c^2 (2E' + 2E) + Q.
  Sum of ns/CNEnergyQ.step_mode over the box; the nonlinear term sums to zero (ns/NonlinOrth.nonlin_orth).
    k2_nn      |k|^2 >= 0
    sum_G      the box sum of the one-mode expression
    box_step   the statement
  Lean 4 core plus ns/CNEnergyQ, ns/NonlinOrth, ns/DualQuad, ns/GridCoer, stmt/NSCNR. Proofs by hand.
-/
import ns.CNEnergyQ
import ns.NonlinOrth
import ns.DualQuad
import ns.GridCoer
import stmt.NSCNR

namespace CNEnergyBox
open LibRat LibRing GalerkinQ GalerkinCN FlatV Open.NS

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem k2_nn (k : K3) : ratPos.nn (k2 k) := GridCoer.k2_nn k

/-- The one-mode expression of ns/CNEnergyQ.step_mode in terms of its four sums. -/
def G (c h x1 x2 xr d : Q) : Q :=
  A (A (A (A (M (M (qI 2) c) x1) (M (M c c) (A (A x2 x2) (A x1 x1)))) xr) (N (M (M (qI 2) c) x2)))
    (M (M (M (M (qI 2) (qI 2)) c) h) d)

theorem sum_G (c h : Q) (f1 f2 fr fd : K3 → Q) : ∀ l : List K3,
    lsumK (fun k => G c h (f1 k) (f2 k) (fr k) (fd k)) l
      = G c h (lsumK f1 l) (lsumK f2 l) (lsumK fr l) (lsumK fd l)
  | [] => by
    show ratR.zero = G c h ratR.zero ratR.zero ratR.zero ratR.zero
    unfold G
    lib_ring
  | k :: l => by
    show A (G c h (f1 k) (f2 k) (fr k) (fd k)) (lsumK (fun k => G c h (f1 k) (f2 k) (fr k) (fd k)) l)
      = G c h (A (f1 k) (lsumK f1 l)) (A (f2 k) (lsumK f2 l)) (A (fr k) (lsumK fr l)) (A (fd k) (lsumK fd l))
    rw [sum_G c h f1 f2 fr fd l]
    unfold G
    lib_ring

theorem lsum_nn (f : K3 → Q) (h : ∀ k, ratPos.nn (f k)) : ∀ l : List K3, ratPos.nn (lsumK f l)
  | [] => ratPos.nn_zero
  | k :: l => ratPos.nn_add _ _ (h k) (lsum_nn f h l)

/-- **The energy step summed over the box.** -/
theorem box_step (R : Nat) (ν h c : Q) (a a' : K3 → V) (hν : ratPos.nn ν) (hh : ratPos.nn h)
    (hc : ratPos.nn c) (hR : ∀ k, vconj (mid a a' k) = mid a a' (kneg k))
    (hD : ∀ k, kdot k (mid a a' k) = cz) :
    ratPos.nn (A (A (A (M (M (qI 2) c) (lsumK (fun k => vnorm2 (a k)) (box R)))
      (M (M c c) (A (A (lsumK (fun k => vnorm2 (a' k)) (box R)) (lsumK (fun k => vnorm2 (a' k)) (box R)))
        (A (lsumK (fun k => vnorm2 (a k)) (box R)) (lsumK (fun k => vnorm2 (a k)) (box R))))))
      (lsumK (fun k => vnorm2 (cnRes R ν h a a' k)) (box R)))
      (N (M (M (qI 2) c) (lsumK (fun k => vnorm2 (a' k)) (box R))))) := by
  have pm : ∀ k, ratPos.nn (G c h (vnorm2 (a k)) (vnorm2 (a' k)) (vnorm2 (cnRes R ν h a a' k))
      (vdot (mid a a' k) (nonlin R (mid a a') k))) := fun k =>
    CNEnergyQ.step_mode (a k) (a' k) (nonlin R (mid a a') k) h (mulQ ν (k2 k)) c hc hh
      (ratPos.nn_mul _ _ hν (k2_nn k))
  have s := lsum_nn _ pm (box R)
  rw [sum_G] at s
  have z : lsumK (fun k => vdot (mid a a' k) (nonlin R (mid a a') k)) (box R) = ratR.zero := by
    rw [lsum_congr _ (fun k => vdot (nonlin R (mid a a') k) (mid a a' k))
      (fun k => DualQuad.vdot_comm _ _) (box R)]
    exact NonlinOrth.nonlin_orth R (mid a a') hR hD
  rw [z] at s
  unfold G at s
  exact PpLip.nn_eq (by lib_ring) s

end CNEnergyBox

#print axioms CNEnergyBox.k2_nn
#print axioms CNEnergyBox.G
#print axioms CNEnergyBox.sum_G
#print axioms CNEnergyBox.lsum_nn
#print axioms CNEnergyBox.box_step
