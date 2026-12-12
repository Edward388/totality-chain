/-
  lib/ChebSum.lean — T46 shared library: Chebyshev polynomials of the second kind as sums of those of the
  first kind, coefficientwise, over any commutative ring (telescoping lib/ChebTU.two_T):
    tsum n k       Σ_(i<k) 2 T_(n+2+2i)
    u_tsum         U_(n+2k) ≡ U_n + Σ_(i<k) 2 T_(n+2+2i)
  e.g. U_(2k) ≡ 1 + 2 (T_2 + T_4 + … + T_(2k)),  U_(2k+1) ≡ 2 (T_1 + T_3 + … + T_(2k+1)).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ChebTU

namespace LibChebSum
open DetChain LibRing LibPoly LibSylvRes LibSylvScal LibCfMul LibResCoprime LibChebPoly LibChebU LibChebTU

variable {R : Type} (K : CRing R)

def tsum (n : Nat) : Nat → List R
  | 0 => []
  | k + 1 => addP K (mulC K (two K) (chT K (n + 2))) (tsum (n + 2) k)

/-- **U_(n+2k) ≡ U_n + Σ_(i<k) 2 T_(n+2+2i).** -/
theorem u_tsum : ∀ (k n : Nat), CEq K (chU K (n + 2 * k)) (addP K (chU K n) (tsum K n k))
  | 0, n => fun j => by
    show cf K (chU K (n + 2 * 0)) j = cf K (addP K (chU K n) []) j
    rw [cf_addP, show n + 2 * 0 = n by lib_nat]; show _ = K.add _ K.zero; lib_ring
  | k + 1, n => fun j => by
    rw [show n + 2 * (k + 1) = n + 2 + 2 * k by lib_nat, u_tsum k (n + 2) j, cf_addP, cf_addP]
    show _ = K.add _ (cf K (addP K (mulC K (two K) (chT K (n + 2))) (tsum K (n + 2) k)) j)
    rw [cf_addP, two_T K n j, cf_addP, cf_mulC]; lib_ring

theorem demo_ts : (List.range 7).map (cf LibInt.intR (chU LibInt.intR 4))
    = (List.range 7).map (cf LibInt.intR (addP LibInt.intR (chU LibInt.intR 0) (tsum LibInt.intR 0 2))) := by decide

end LibChebSum

#print axioms LibChebSum.u_tsum
#print axioms LibChebSum.demo_ts
