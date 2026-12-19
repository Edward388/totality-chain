/-
  ns/WienerEps.lean — T37 goal G795cnB-S5b (uniform residuals): if every residual of the run of ns/WienerRun has
  Wiener size at most eps, then R_0 + ... + R_{T-1} <= T eps, and so the Wiener norm of the run satisfies
      X_T <= X_0 + T eps.
    rsum_le      the residual sum bound
    run_eps      the statement
  Lean 4 core plus ns/WienerRun. Proofs by hand.
-/
import ns.WienerRun

namespace WienerEps
open LibRat LibRing GalerkinQ FlatV BdLip CxBd ShiftSum VAbs WienerImp WienerRun

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **R_0 + ... + R_{T-1} <= T eps when every R_t <= eps.** -/
theorem rsum_le (R : Nat) (r : Nat → K3 → V) (eps : Q)
    (hr : ∀ t, ratPos.nn (A eps (N (wn R (r t))))) :
    ∀ T, ratPos.nn (A (M (castN ratR T) eps) (N (rsum R r T)))
  | 0 => ShiftSum.nn_eq _ ratR.zero
      (by show A (M ratR.zero eps) (N ratR.zero) = ratR.zero; lib_ring) ratPos.nn_zero
  | T + 1 => by
    have ih := rsum_le R r eps hr T
    exact ShiftSum.nn_eq _ (A (A (M (castN ratR T) eps) (N (rsum R r T))) (A eps (N (wn R (r T)))))
      (by
        show A (M (A ratR.one (castN ratR T)) eps) (N (A (rsum R r T) (wn R (r T)))) = _
        generalize castN ratR T = c
        generalize rsum R r T = S
        generalize wn R (r T) = x
        lib_ring)
      (ratPos.nn_add _ _ ih (hr T))

/-- **X_T <= X_0 + T eps for a run of small implicit steps with residuals of size at most eps.** -/
theorem run_eps (R : Nat) (h nu eps : Q) (hh : ratPos.nn h) (hnu : ratPos.nn nu) (a r : Nat → K3 → V)
    (hs : ∀ t q, inBox R q = false → vabs (a (t + 1) q) = ratR.zero)
    (hrel : ∀ t k, k ∈ box R →
      vsc (A ratR.one (M (M h nu) (k2 k))) (a (t + 1) k) = vadd (vadd (a t k) (r t k)) (vsc h (nonlin R (a (t + 1)) k)))
    (hsmall : ∀ t, ratPos.nn (A nu (N (M c48 (wn R (a (t + 1)))))))
    (hr : ∀ t, ratPos.nn (A eps (N (wn R (r t))))) (T : Nat) :
    ratPos.nn (A (A (wn R (a 0)) (M (castN ratR T) eps)) (N (wn R (a T)))) := by
  have b1 := run_bd R h nu hh hnu a r hs hrel hsmall T
  have b2 := rsum_le R r eps hr T
  exact ShiftSum.nn_eq _ (A (A (A (wn R (a 0)) (rsum R r T)) (N (wn R (a T))))
      (A (M (castN ratR T) eps) (N (rsum R r T))))
    (by
      generalize wn R (a 0) = X0
      generalize M (castN ratR T) eps = E
      generalize rsum R r T = S
      generalize wn R (a T) = XT
      lib_ring)
    (ratPos.nn_add _ _ b1 b2)

end WienerEps

#print axioms WienerEps.rsum_le
#print axioms WienerEps.run_eps
