/-
  lib/BinomProdLC.lean — T46 shared library (G1365): products of shifted binomial rows are log-concave.

  Ordered commutative ring (YMChain.ORing) with 1 ≠ 0:
    bp n m d k     C(n,k) C(m,k+d)   (image in the ring)
    bp_lc          bp n m d k · bp n m d (k+2) ≤ bp n m d (k+1)²
  (Generalizes LibNarayanaLC: n = m, d = 1.) Lean 4 core only, proofs by hand, no axioms.
-/
import lib.LCBinom
import lib.LCSpread
import lib.PascalLC

namespace LibBinomProdLC
open DetChain LibRing YMChain LibLCBinom LibLCSpread LibPascalLC

variable {R : Type} (K : CRing R) (O : ORing K)

def bp (n m d k : Nat) : R := K.mul (castN K (LibBinom.C n k)) (castN K (LibBinom.C m (k + d)))

theorem bp_lc (h10 : K.one ≠ K.zero) (n m d k : Nat) :
    O.le (K.mul (bp K n m d k) (bp K n m d (k + 2))) (K.mul (bp K n m d (k + 1)) (bp K n m d (k + 1))) := by
  have c := fun a j => LibLCHeat.castN_nonneg K O (LibBinom.C a j)
  have h2 := binom_lc K O h10 m (k + d)
  have h := mul_le_mul2 K O _ _ _ _ (O.mul_nonneg _ _ (c n k) (c n (k + 2))) (binom_lc K O h10 n k)
    (O.mul_nonneg _ _ (c m (k + d)) (c m (k + d + 2))) h2
  rw [show k + d + 2 = k + 2 + d by lib_nat, show k + d + 1 = k + 1 + d by lib_nat] at h
  unfold bp
  exact congr_le K O (by lib_ring) (by lib_ring) h

end LibBinomProdLC

#print axioms LibBinomProdLC.bp_lc
