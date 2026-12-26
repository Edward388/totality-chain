/-
  ns/Enst2DCN.lean — T37 goal G795cnB2-c (two-dimensional good runs): along a good approximate Crank-Nicolson run
  (stmt/NSCNR2.CNRunG: residual sum |r_t|^2 <= h^4 at every step, real states) whose states stay in the
  two-dimensional class (ns/Plane2DS.TwoD), with h = 1/N,
      2 h ν E_t <= 2 h ν E_0 + t h^4,
  uniformly in the truncation R (ns/Enst2DDiss.enst2d_runD with ε = h^4). So E_t <= E_0 + t h^3 / (2 ν), and over
  t <= T N steps E_t <= E_0 + T h^2 / (2 ν).
    res_nn      the residual bound of CNStepE (leQ, qsum) as ratPos.nn of a difference of lsumK
    mid_real    the midpoint of two real states is real
    enst2d_cn   the statement
  Lean 4 core plus ns/Enst2DDiss, ns/MfieldReal, stmt/NSCNR2, hodge/QLe. Proofs by hand.
-/
import ns.Enst2DDiss
import ns.MfieldReal
import stmt.NSCNR2
import hodge.QLe

namespace Enst2DCN
open LibRat LibRing GalerkinQ FlatV GalerkinCN Triad2D Plane2DS Open.NS

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **The residual bound of one approximate step, as ratPos.nn.** -/
theorem res_nn (R : Nat) (ν h ε : Q) (a a' : K3 → V) (hs : CNStepE R ν h ε a a') :
    ratPos.nn (A ε (N (lsumK (fun k => vnorm2 (cnRes R ν h a a' k)) (box R)))) := by
  have e := @QLe.nn_sub_of_le (qsum (box R) (fun k => vnorm2 (cnRes R ν h a a' k))) ε hs.2
  rw [qsum_lsum] at e
  exact e

/-- **The midpoint of two real states is real.** -/
theorem mid_real (a a' : K3 → V) (ha : ∀ k, vconj (a k) = a (kneg k)) (ha' : ∀ k, vconj (a' k) = a' (kneg k)) :
    ∀ k, vconj (mid a a' k) = mid a a' (kneg k) := by
  intro k
  show vconj (vsc halfQ (vadd (a k) (a' k))) = vsc halfQ (vadd (a (kneg k)) (a' (kneg k)))
  rw [MfieldReal.vconj_vsc, MfieldReal.vconj_vadd, ha k, ha' k]

/-- **Two-dimensional good runs: 2 h ν E_t <= 2 h ν E_0 + t h^4, uniformly in R.** -/
theorem enst2d_cn (R Nn : Nat) (ν : Q) (L : List (K3 × V)) (a : Nat → K3 → V) (ψ : Nat → K3 → Cx)
    (hrun : CNRunG R Nn ν L a) (h2 : ∀ t, TwoD (a t) (ψ t)) :
    ∀ t, ratPos.nn (A (A (M (M (qI 2) (M (invQ (qI (Int.ofNat Nn))) ν))
          (lsumK (fun k => M (k2 k) (vnorm2 (a 0 k))) (box R)))
        (M (castN ratR t) (pow4 (invQ (qI (Int.ofNat Nn))))))
      (N (M (M (qI 2) (M (invQ (qI (Int.ofNat Nn))) ν)) (lsumK (fun k => M (k2 k) (vnorm2 (a t k))) (box R))))) :=
  Enst2DDiss.enst2d_runD R ν (invQ (qI (Int.ofNat Nn))) (pow4 (invQ (qI (Int.ofNat Nn)))) a ψ h2
    (fun t => mid_real (a t) (a (t + 1)) (hrun.2 t).2.1 (hrun.2 (t + 1)).2.1)
    (fun t => res_nn R ν (invQ (qI (Int.ofNat Nn))) (pow4 (invQ (qI (Int.ofNat Nn)))) (a t) (a (t + 1)) (hrun.1.2 t))

end Enst2DCN

#print axioms Enst2DCN.res_nn
#print axioms Enst2DCN.mid_real
#print axioms Enst2DCN.enst2d_cn
