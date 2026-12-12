/-
  lib/NormOnePow.lean — T46 shared library: the elements of norm 1 are the (p−1)-th powers t^p / t
  (characteristic p = k+1 ≥ 2; nonzero elements invertible and more than p^e distinct elements of F_(p^(e+1)) in R):
    norm_one_pow    N_(e+1)(z) = 1 ⇒ ∃ t b, b t = 1 ∧ t^p = z t
    norm_one_conv   no zero divisors, t^(p^e) = t, b t = 1, t^p = z t ⇒ N_e(z) = 1
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ASRootIff

namespace LibNormOnePow
open DetChain LibRing LibNormFp

variable {R : Type} [DecidableEq R] (K : CRing R) (k : Nat) (hp : LibZp.Prime1 k) (hc : castN K (k + 1) = K.zero)

include hp hc in
theorem norm_one_pow (hK : NoZD K) (h10 : K.one ≠ K.zero) (hinv : ∀ x : R, x ≠ K.zero → ∃ y, K.mul x y = K.one)
    (k' : Nat) (hk : k = k' + 1) (e : Nat) (L : List R) (hd : LibPoly.Dist L) (hL : (k + 1) ^ e < L.length)
    (hfix : ∀ θ, θ ∈ L → pw K θ ((k + 1) ^ (e + 1)) = θ) (z : R) (hN : nrmF K k z (e + 1) = K.one) :
    ∃ t b : R, K.mul b t = K.one ∧ pw K t (k + 1) = K.mul z t :=
  match LibH90Full.h90_full K k hp hc hK h10 hinv k' hk e L hd hL hfix z hN with
  | ⟨b, t, ht, hz⟩ => ⟨t, b, ht, by
      rw [hz]
      calc pw K t (k + 1) = K.mul (K.mul b t) (pw K t (k + 1)) := by rw [ht]; lib_ring
        _ = K.mul (K.mul b (pw K t (k + 1))) t := by generalize pw K t (k + 1) = u; lib_ring⟩

omit [DecidableEq R] in
theorem norm_one_conv (hK : NoZD K) (z t b : R) (e : Nat) (htf : pw K t ((k + 1) ^ e) = t) (hbt : K.mul b t = K.one)
    (hz : pw K t (k + 1) = K.mul z t) : nrmF K k z e = K.one := by
  have hbf : pw K b ((k + 1) ^ e) = b :=
    LibFixPowInv.fix_inv K _ t b htf ((by lib_ring : K.mul t b = K.mul b t).trans hbt)
  apply LibH90Unit.h90_conv K k hK z b t e hbt hbf
  calc z = K.mul z (K.mul b t) := by rw [hbt]; lib_ring
    _ = K.mul b (K.mul z t) := by lib_ring
    _ = K.mul b (pw K t (k + 1)) := by rw [hz]

end LibNormOnePow

#print axioms LibNormOnePow.norm_one_pow
#print axioms LibNormOnePow.norm_one_conv
