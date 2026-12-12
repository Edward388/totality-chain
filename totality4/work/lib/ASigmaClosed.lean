/-
  lib/ASigmaClosed.lean — T46 shared library (for agent1/agent2 (divisor functions: closed form at prime powers)):
    geo_closed     (P − 1) · geo(P, e) = P^(e+1) − 1
    sigk_closed    p prime:  (p^k − 1) σ_k(p^e) = (p^k)^(e+1) − 1
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ASigmaSub

namespace LibASigmaClosed
open DetChain LibInt LibAFusionCount

def ipow (P : Int) : Nat → Int
  | 0 => 1
  | e + 1 => ipow P e * P

theorem geo_closed (P : Int) : ∀ e, (P - 1) * geo P e = ipow P (e + 1) - 1
  | 0 => by show (P - 1) * 1 = 1 * P - 1; generalize P = X; lib_int
  | e + 1 => by
    have ih := geo_closed P e
    show (P - 1) * (1 + P * geo P e) = ipow P (e + 1) * P - 1
    have h : (P - 1) * (1 + P * geo P e) = (P - 1) + P * ((P - 1) * geo P e) := by
      generalize geo P e = G; generalize P = X; lib_int
    rw [h, ih]
    generalize ipow P (e + 1) = Q; generalize P = X; lib_int

theorem sigk_closed {p : Nat} (hp : LibPrimePow.Prime p) (k e : Nat) :
    (((p ^ k : Nat) : Int) - 1) * LibDivFun.sig intR k (p ^ e) = ipow ((p ^ k : Nat) : Int) (e + 1) - 1 := by
  rw [LibAFusionSigmaK.sigk_geo hp]; exact geo_closed _ e

end LibASigmaClosed

#print axioms LibASigmaClosed.geo_closed
#print axioms LibASigmaClosed.sigk_closed
