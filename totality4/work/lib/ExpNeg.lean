/-
  lib/ExpNeg.lean — T46 shared library: exp(x)·exp(−x) = 1 at the level of coefficients (ordered field, 1 ≠ 0).
    et_congr                x = y ⇒ et x n = et y n
    exp_neg_zero            Σ_{i+j=0} x^i/i!·(−x)^j/j! = 1
    exp_neg_succ            Σ_{i+j=n+1} x^i/i!·(−x)^j/j! = 0
    exp_add_conv            et (x + y) = et x ⋆ et y, restated for a sum known to be s
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ExpBinom
import lib.ExpMono

namespace LibExpNeg
open DetChain LibRing LibCS LibGron LibCauchy LibExpCauchy LibExpMono LibExpBinom LibConvAnti

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

theorem et_congr {x y : R} (h : x = y) (n : Nat) : et K P F x n = et K P F y n := by rw [h]

include h10 in
/-- et x ⋆ et y = et s whenever x + y = s. -/
theorem exp_add_conv {x y s : R} (h : K.add x y = s) (n : Nat) :
    conv K (et K P F x) (et K P F y) n = et K P F s n :=
  (et_binom K P F h10 x y n).symm.trans (et_congr K P F h n)

theorem exp_neg_zero (x : R) : conv K (et K P F x) (et K P F (K.neg x)) 0 = K.one := by
  show K.mul K.one K.one = K.one; lib_ring

include h10 in
/-- **exp(x)·exp(−x) = 1**: every positive coefficient of the product vanishes. -/
theorem exp_neg_succ (x : R) (n : Nat) : conv K (et K P F x) (et K P F (K.neg x)) (n + 1) = K.zero := by
  have h : K.add x (K.neg x) = K.zero := by lib_ring
  rw [exp_add_conv K P F h10 h (n + 1)]
  exact et_zero K P F n

end LibExpNeg

#print axioms LibExpNeg.et_congr
#print axioms LibExpNeg.exp_add_conv
#print axioms LibExpNeg.exp_neg_zero
#print axioms LibExpNeg.exp_neg_succ
