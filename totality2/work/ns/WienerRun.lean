/-
  ns/WienerRun.lean — T37 goal G795cnB-S5a (a run of implicit steps with residuals): for a sequence of states a_t
  where every step t -> t + 1 solves the implicit step up to the residual r_t (ns/WienerImpRes) and every new state
  is small (48 X_{t+1} <= nu), the Wiener norm satisfies X_T <= X_0 + R_0 + ... + R_{T-1}.
    wn, rsum     the Wiener norm of a state and the partial sums of the residual sizes
    run_bd       the statement
  Lean 4 core plus ns/WienerImpRes. Proofs by hand.
-/
import ns.WienerImpRes

namespace WienerRun
open LibRat LibRing GalerkinQ FlatV BdLip CxBd ShiftSum VAbs WienerImp

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- The Wiener norm of a state on the box. -/
def wn (R : Nat) (u : K3 → V) : Q := lsumK (fun q => vabs (u q)) (box R)

/-- R_0 + ... + R_{T-1}. -/
def rsum (R : Nat) (r : Nat → K3 → V) : Nat → Q
  | 0 => ratR.zero
  | T + 1 => A (rsum R r T) (wn R (r T))

/-- **X_T <= X_0 + R_0 + ... + R_{T-1}.** -/
theorem run_bd (R : Nat) (h nu : Q) (hh : ratPos.nn h) (hnu : ratPos.nn nu) (a r : Nat → K3 → V)
    (hs : ∀ t q, inBox R q = false → vabs (a (t + 1) q) = ratR.zero)
    (hrel : ∀ t k, k ∈ box R →
      vsc (A ratR.one (M (M h nu) (k2 k))) (a (t + 1) k) = vadd (vadd (a t k) (r t k)) (vsc h (nonlin R (a (t + 1)) k)))
    (hsmall : ∀ t, ratPos.nn (A nu (N (M c48 (wn R (a (t + 1))))))) :
    ∀ T, ratPos.nn (A (A (wn R (a 0)) (rsum R r T)) (N (wn R (a T))))
  | 0 => ShiftSum.nn_eq _ ratR.zero (by show A (A (wn R (a 0)) ratR.zero) (N (wn R (a 0))) = ratR.zero; lib_ring)
      ratPos.nn_zero
  | T + 1 => by
    have ih := run_bd R h nu hh hnu a r hs hrel hsmall T
    have st := WienerImpRes.res_step R h nu hh hnu (a T) (r T) (a (T + 1)) (hs T) (hrel T) (hsmall T)
    exact ShiftSum.nn_eq _ (A (A (A (wn R (a 0)) (rsum R r T)) (N (wn R (a T))))
        (A (A (wn R (a T)) (wn R (r T))) (N (wn R (a (T + 1))))))
      (by
        show A (A (wn R (a 0)) (A (rsum R r T) (wn R (r T)))) (N (wn R (a (T + 1)))) = _
        generalize wn R (a 0) = X0
        generalize rsum R r T = S
        generalize wn R (a T) = XT
        generalize wn R (r T) = RT
        generalize wn R (a (T + 1)) = X1
        lib_ring)
      (ratPos.nn_add _ _ ih st)

end WienerRun

#print axioms WienerRun.wn
#print axioms WienerRun.rsum
#print axioms WienerRun.run_bd
