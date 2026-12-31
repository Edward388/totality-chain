/-
  ns/CNWtId.lean — T37 goal G795cnR3-L-7d-1 (the Crank-Nicolson form of the higher event chain): the event chain
  ns/EventH2 .. ns/EventH5 is proved for the backward-Euler step EnstStep.Step, while the runs of G795cnR3 are
  approximate Crank-Nicolson runs. This file gives the CN step identity for an arbitrary weight W on the box,
  the identity behind every weighted sum sum |k|^(2s) |a_k|^2 of that chain: for a, a' with midpoint m and residual
  r = cnRes R nu h a a',
      sum W |a'|^2 = sum W |a|^2 + 2h sum W <m, N(m)> - 2h sum nu |k|^2 W |m|^2 + 2 sum W <m, r>
  (wt_id), and with W, nu, h >= 0 the viscous sum may be dropped (wt_le).
    wt_id, wt_le
  Lean 4 core plus ns/CNEnstQ. Proofs by hand.
-/
import ns.CNEnstQ

namespace CNWtId
open LibRat LibRing GalerkinQ GalerkinCN FlatV Open.NS CNEnstQ

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **The CN step identity with any weight.** -/
theorem wt_id (R : Nat) (ν h : Q) (W : K3 → Q) (a a' : K3 → V) :
    lsumK (fun k => M (W k) (vnorm2 (a' k))) (box R)
      = G4 h (lsumK (fun k => M (W k) (vnorm2 (a k))) (box R))
          (lsumK (fun k => M (W k) (vdot (mid a a' k) (nonlin R (mid a a') k))) (box R))
          (lsumK (fun k => M (mulQ ν (k2 k)) (M (W k) (vnorm2 (mid a a' k)))) (box R))
          (lsumK (fun k => M (W k) (vdot (mid a a' k) (cnRes R ν h a a' k))) (box R)) := by
  rw [lsum_congr _ _ (fun k => mode_w (a k) (a' k) (nonlin R (mid a a') k) h (mulQ ν (k2 k)) (W k)) (box R)]
  exact sum_G4 h (fun k => M (W k) (vnorm2 (a k)))
    (fun k => M (W k) (vdot (mid a a' k) (nonlin R (mid a a') k)))
    (fun k => M (mulQ ν (k2 k)) (M (W k) (vnorm2 (mid a a' k))))
    (fun k => M (W k) (vdot (mid a a' k) (cnRes R ν h a a' k))) (box R)

/-- **Dropping the viscous sum** for a nonnegative weight. -/
theorem wt_le (R : Nat) (ν h : Q) (hν : ratPos.nn ν) (hh : ratPos.nn h) (W : K3 → Q) (hW : ∀ k, ratPos.nn (W k))
    (a a' : K3 → V) :
    ratPos.nn (A (A (A (lsumK (fun k => M (W k) (vnorm2 (a k))) (box R))
        (M (M (qI 2) h) (lsumK (fun k => M (W k) (vdot (mid a a' k) (nonlin R (mid a a') k))) (box R))))
        (M (qI 2) (lsumK (fun k => M (W k) (vdot (mid a a' k) (cnRes R ν h a a' k))) (box R))))
      (N (lsumK (fun k => M (W k) (vnorm2 (a' k))) (box R)))) := by
  rw [wt_id R ν h W a a']
  have hv : ratPos.nn (lsumK (fun k => M (mulQ ν (k2 k)) (M (W k) (vnorm2 (mid a a' k)))) (box R)) :=
    CNEnergyBox.lsum_nn _ (fun k => ratPos.nn_mul _ _ (ratPos.nn_mul _ _ hν (CNEnergyBox.k2_nn k))
      (ratPos.nn_mul _ _ (hW k) (CNEnergyQ.vn_nn _))) (box R)
  unfold G4
  exact PpLip.nn_eq (by lib_ring) (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ CNEnergyQ.ex2 hh) hv)

end CNWtId

#print axioms CNWtId.wt_id
#print axioms CNWtId.wt_le
