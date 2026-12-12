/-
  lib/TPDeriv2.lean — T46 shared library (G958–G959): second Euler derivative and the derivative of products with inverses.

    dlt2_of_log     δθ = θ·L ⇒ δ(δθ) = θ·(L·L + δL)          (Σ k⁴cᵏq^{k²} side: heat-kernel variance)
    dlt_mul_inv     uv = 1 ⇒ δ(a·v) = δa·v − a·v²·δu          (for each term of δL)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TPDeriv

namespace LibTPDeriv2
open DetChain LibRing LibTPoly LibTPChar LibTPDeriv

variable {R : Type} (K : CRing R) (N : Nat)

theorem dlt2_of_log (θ L : TP R N) (h : dlt K N θ = (tpR K N).mul θ L) :
    dlt K N (dlt K N θ) = (tpR K N).mul θ ((tpR K N).add ((tpR K N).mul L L) (dlt K N L)) := by
  rw [h, dlt_mul, h]; lib_ring

theorem dlt_mul_inv (a u v : TP R N) (h : (tpR K N).mul u v = (tpR K N).one) :
    dlt K N ((tpR K N).mul a v)
      = (tpR K N).add ((tpR K N).mul (dlt K N a) v) ((tpR K N).neg ((tpR K N).mul ((tpR K N).mul a ((tpR K N).mul v v)) (dlt K N u))) := by
  rw [dlt_mul, dlt_inv K N u v h]; lib_ring

end LibTPDeriv2

#print axioms LibTPDeriv2.dlt2_of_log
#print axioms LibTPDeriv2.dlt_mul_inv
