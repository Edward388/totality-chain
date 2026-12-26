/-
  ns/CNEnstQ.lean — T37 goal G795cnB2-a (the enstrophy step of an approximate Crank-Nicolson step): for a, a' with
  the midpoint m = (a + a')/2, the residual r = cnRes R nu h a a' (stmt/NSCNR) and the weight |k|^2 (k2),
      sum |k|^2 |a'_k|^2 = sum |k|^2 |a_k|^2 + 2h T - 2h sum nu |k|^2 |k|^2 |m_k|^2 + 2 sum |k|^2 <m_k, r_k>
  over the box, with the stretching term T = sum |k|^2 <m_k, N(m)_k> kept (it does not vanish in three dimensions,
  unlike the energy case ns/CNEnergyBox). Exact identity: ns/CNEnergyQ.mode_id weighted by |k|^2 and summed.
    G4          the right-hand side as a function of its four sums
    mode_w      one mode, with an arbitrary weight w
    sum_G4      the box sum of G4 is G4 of the box sums
    enst_id     the statement
    enst_le     the viscous sum dropped (nu, h >= 0): an upper bound by the stretching and residual terms
  Lean 4 core plus ns/CNEnergyBox. Proofs by hand.
-/
import ns.CNEnergyBox
import stmt.NSCNR

namespace CNEnstQ
open LibRat LibRing GalerkinQ GalerkinCN FlatV Open.NS

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- The right-hand side of the step identity in terms of its four sums. -/
def G4 (h x1 x2 x3 x4 : Q) : Q :=
  A (A (A x1 (M (M (qI 2) h) x2)) (N (M (M (qI 2) h) x3))) (M (qI 2) x4)

/-- **One mode, weighted by w.** -/
theorem mode_w (a a' Nv : V) (h κ w : Q) :
    M w (vnorm2 a') = G4 h (M w (vnorm2 a)) (M w (vdot (vsc halfQ (vadd a a')) Nv))
      (M κ (M w (vnorm2 (vsc halfQ (vadd a a')))))
      (M w (vdot (vsc halfQ (vadd a a'))
        (vadd a' (vneg (vadd a (vsc h (vadd Nv (vneg (vsc κ (vsc halfQ (vadd a a'))))))))))) := by
  rw [CNEnergyQ.mode_id a a' Nv h κ]
  unfold G4
  lib_ring

theorem sum_G4 (h : Q) (f1 f2 f3 f4 : K3 → Q) : ∀ l : List K3,
    lsumK (fun k => G4 h (f1 k) (f2 k) (f3 k) (f4 k)) l
      = G4 h (lsumK f1 l) (lsumK f2 l) (lsumK f3 l) (lsumK f4 l)
  | [] => by
    show ratR.zero = G4 h ratR.zero ratR.zero ratR.zero ratR.zero
    unfold G4
    lib_ring
  | k :: l => by
    show A (G4 h (f1 k) (f2 k) (f3 k) (f4 k)) (lsumK (fun k => G4 h (f1 k) (f2 k) (f3 k) (f4 k)) l)
      = G4 h (A (f1 k) (lsumK f1 l)) (A (f2 k) (lsumK f2 l)) (A (f3 k) (lsumK f3 l)) (A (f4 k) (lsumK f4 l))
    rw [sum_G4 h f1 f2 f3 f4 l]
    unfold G4
    lib_ring

/-- **The enstrophy step identity summed over the box.** -/
theorem enst_id (R : Nat) (ν h : Q) (a a' : K3 → V) :
    lsumK (fun k => M (k2 k) (vnorm2 (a' k))) (box R)
      = G4 h (lsumK (fun k => M (k2 k) (vnorm2 (a k))) (box R))
          (lsumK (fun k => M (k2 k) (vdot (mid a a' k) (nonlin R (mid a a') k))) (box R))
          (lsumK (fun k => M (mulQ ν (k2 k)) (M (k2 k) (vnorm2 (mid a a' k)))) (box R))
          (lsumK (fun k => M (k2 k) (vdot (mid a a' k) (cnRes R ν h a a' k))) (box R)) := by
  rw [lsum_congr _ _ (fun k => mode_w (a k) (a' k) (nonlin R (mid a a') k) h (mulQ ν (k2 k)) (k2 k)) (box R)]
  exact sum_G4 h (fun k => M (k2 k) (vnorm2 (a k)))
    (fun k => M (k2 k) (vdot (mid a a' k) (nonlin R (mid a a') k)))
    (fun k => M (mulQ ν (k2 k)) (M (k2 k) (vnorm2 (mid a a' k))))
    (fun k => M (k2 k) (vdot (mid a a' k) (cnRes R ν h a a' k))) (box R)

/-- **Dropping the viscous sum**: the weighted norm of a' is at most that of a plus the stretching and residual
terms. -/
theorem enst_le (R : Nat) (ν h : Q) (hν : ratPos.nn ν) (hh : ratPos.nn h) (a a' : K3 → V) :
    ratPos.nn (A (A (A (lsumK (fun k => M (k2 k) (vnorm2 (a k))) (box R))
        (M (M (qI 2) h) (lsumK (fun k => M (k2 k) (vdot (mid a a' k) (nonlin R (mid a a') k))) (box R))))
        (M (qI 2) (lsumK (fun k => M (k2 k) (vdot (mid a a' k) (cnRes R ν h a a' k))) (box R))))
      (N (lsumK (fun k => M (k2 k) (vnorm2 (a' k))) (box R)))) := by
  rw [enst_id R ν h a a']
  have hv : ratPos.nn (lsumK (fun k => M (mulQ ν (k2 k)) (M (k2 k) (vnorm2 (mid a a' k)))) (box R)) :=
    CNEnergyBox.lsum_nn _ (fun k => ratPos.nn_mul _ _ (ratPos.nn_mul _ _ hν (CNEnergyBox.k2_nn k))
      (ratPos.nn_mul _ _ (CNEnergyBox.k2_nn k) (CNEnergyQ.vn_nn _))) (box R)
  unfold G4
  exact PpLip.nn_eq (by lib_ring) (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ CNEnergyQ.ex2 hh) hv)

end CNEnstQ

#print axioms CNEnstQ.mode_w
#print axioms CNEnstQ.sum_G4
#print axioms CNEnstQ.enst_id
#print axioms CNEnstQ.enst_le
