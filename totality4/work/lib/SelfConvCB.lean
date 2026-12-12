/-
  lib/SelfConvCB.lean — T46 shared library (G1374g piece): reflected-pair Cauchy–Binet identity for a self-convolution.

  For any sequence A (commutative ring), T = A ⋆ A, B = sh A (B_0 = 0, B_(m+1) = A_m), N = n+1:
    dl_sh_succ, dl_sh_zero   dl B (p+1) (q+1) = A_(p+1)A_q − A_pA_(q+1), dl B 0 (q+1) = A_0 A_q
    cb_reflect   T_N² − T_n T_(N+1) = Σ_(j, j' ≤ N+1) [j < j'] · dl B (N+1−j') (N+1−j) · dl B j j'
  where dl B p q = B_(p+1) B_q − B_p B_(q+1) (LibDeltaTP2.dl). Every 2×2 row minor of the Toeplitz matrix is the reflected column minor.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SelfConvNB1

namespace LibSelfConvCB
open DetChain LibRing LibSum LibSemi LibToeplitzLC LibCauchyBinet2

variable {R : Type} (K : CRing R)

theorem cb_reflect (A : Nat → R) (n : Nat) :
    sub K (K.mul (LibNewton.cv K A A (n + 1)) (LibNewton.cv K A A (n + 1))) (K.mul (LibNewton.cv K A A n) (LibNewton.cv K A A (n + 2)))
      = sum (toSemi K) (fun j => sum (toSemi K) (fun j' => K.mul (lt K j j')
          (K.mul (LibDeltaTP2.dl K (LibNewton.sh K A) (n + 2 - j') (n + 2 - j)) (LibDeltaTP2.dl K (LibNewton.sh K A) j j'))) (rng (n + 3))) (rng (n + 3)) := by
  rw [conv_lc K A A n 0]
  apply sum_ext_mem (toSemi K) _ _ (rng (n + 3 + 0)) (fun j hj => ?_)
  apply sum_ext_mem (toSemi K) _ _ (rng (n + 3 + 0)) (fun j' hj' => ?_)
  have h1 : j ≤ n + 1 + 1 := Nat.le_of_lt_succ (LibBinom.mem_rng hj)
  have h2 : j' ≤ n + 1 + 1 := Nat.le_of_lt_succ (LibBinom.mem_rng hj')
  show K.mul (lt K j j') (K.mul (det2A K (tz K A) (n + 1) (n + 1 + 1) j j') (det2B K (tz K A) j j' 0 1)) = _
  rw [LibSelfConvNB1.det2A_eq K A (n + 1) j j', LibSelfConvNB1.det2B_eq K A j j', LibSelfConvNB1.cross_eq K A (n + 1) j j' h1 h2]

/-- dl on the shifted sequence, interior: dl (sh A) (p+1) (q+1) = A_(p+1) A_q − A_p A_(q+1). -/
theorem dl_sh_succ (A : Nat → R) (p q : Nat) :
    LibDeltaTP2.dl K (LibNewton.sh K A) (p + 1) (q + 1) = sub K (K.mul (A (p + 1)) (A q)) (K.mul (A p) (A (q + 1))) := rfl

/-- dl on the shifted sequence, boundary row: dl (sh A) 0 (q+1) = A_0 A_q. -/
theorem dl_sh_zero (A : Nat → R) (q : Nat) :
    LibDeltaTP2.dl K (LibNewton.sh K A) 0 (q + 1) = K.mul (A 0) (A q) := by
  show sub K (K.mul (A 0) (A q)) (K.mul K.zero (A (q + 1))) = _
  unfold sub; lib_ring

end LibSelfConvCB

#print axioms LibSelfConvCB.cb_reflect
#print axioms LibSelfConvCB.dl_sh_succ
#print axioms LibSelfConvCB.dl_sh_zero
