/-
  lib/WeightedDl.lean — T46 shared library (G1374g piece): 2×2 minors of a weighted sequence X_k = w_k A_k.

    wdl_split   X_(p+1) X_q − X_p X_(q+1) = w_p w_(q+1) (A_(p+1)A_q − A_pA_(q+1)) + (w_(p+1) w_q − w_p w_(q+1)) A_(p+1) A_q
    lin_wdl     for w_k = k+1 and q = p+d: X_(p+1)X_(p+d) − X_pX_(p+d+1) = (p+1)(p+d+2) Δ + d · A_(p+1)A_(p+d)
  (the r = 2 case of G61: minors of X split into a log-concavity minor and a nonnegative product). Lean 4 core only, no axioms.
-/
import lib.Binom
import lib.RingTac

namespace LibWeightedDl
open DetChain LibRing

variable {R : Type} (K : CRing R)

theorem wdl_split (w A : Nat → R) (p q : Nat) :
    sub K (K.mul (K.mul (w (p + 1)) (A (p + 1))) (K.mul (w q) (A q))) (K.mul (K.mul (w p) (A p)) (K.mul (w (q + 1)) (A (q + 1))))
      = K.add (K.mul (K.mul (w p) (w (q + 1))) (sub K (K.mul (A (p + 1)) (A q)) (K.mul (A p) (A (q + 1)))))
          (K.mul (sub K (K.mul (w (p + 1)) (w q)) (K.mul (w p) (w (q + 1)))) (K.mul (A (p + 1)) (A q))) := by
  unfold sub; lib_ring

theorem lin_wdl (A : Nat → R) (p d : Nat) :
    sub K (K.mul (K.mul (castN K (p + 2)) (A (p + 1))) (K.mul (castN K (p + d + 1)) (A (p + d))))
        (K.mul (K.mul (castN K (p + 1)) (A p)) (K.mul (castN K (p + d + 2)) (A (p + d + 1))))
      = K.add (K.mul (K.mul (castN K (p + 1)) (castN K (p + d + 2))) (sub K (K.mul (A (p + 1)) (A (p + d))) (K.mul (A p) (A (p + d + 1)))))
          (K.mul (castN K d) (K.mul (A (p + 1)) (A (p + d)))) := by
  simp only [LibBinom.castN_add K]
  unfold sub; lib_ring

end LibWeightedDl

#print axioms LibWeightedDl.wdl_split
#print axioms LibWeightedDl.lin_wdl
