/-
  lib/PtFpPow.lean — T46 shared library: over a ring where every element satisfies a^p = a (e.g. Z/p), a polynomial
  with zero derivative is a p-th power — in particular over Z/p.
    fixed_pow    ∀ a, a^p = a; f' = 0 ⇒ ∃ q, f = q^p
    zp_pow       over Z/p (p = j + 2 prime): f' = 0 ⇒ ∃ q, f = q^p
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PtPerfectPow

namespace LibPtFpPow
open DetChain LibRing LibPolyCRing LibPtDer LibMod LibZp

/-- **a^p = a for all a ⇒ f' = 0 makes f a p-th power.** -/
theorem fixed_pow {R : Type} [DecidableEq R] (K : CRing R) (k : Nat) (hp : Prime1 k) (hc : castN K (k + 1) = K.zero)
    (hK : NoZD K) (h10 : K.one ≠ K.zero) (hfix : ∀ a, pw K a (k + 1) = a) (f : Pt K)
    (h : derT K f = (polyR K).zero) : ∃ q : Pt K, f = pw (polyR K) q (k + 1) :=
  LibPtPerfectPow.perfect_pow K k (fun a => a) hfix hp hc hK h10 f h

/-- **Over Z/p: f' = 0 ⇒ f = q^p.** -/
theorem zp_pow (j : Nat) (hp : Prime1 (j + 1)) (f : @Pt (ZN (j + 1)) (LibEulerCrit.decZN (j + 1)) (znR (j + 1)))
    (h : @derT (ZN (j + 1)) (LibEulerCrit.decZN (j + 1)) (znR (j + 1)) f
      = (@polyR (ZN (j + 1)) (LibEulerCrit.decZN (j + 1)) (znR (j + 1))).zero) :
    ∃ q, f = pw (@polyR (ZN (j + 1)) (LibEulerCrit.decZN (j + 1)) (znR (j + 1))) q (j + 2) :=
  @fixed_pow (ZN (j + 1)) (LibEulerCrit.decZN (j + 1)) (znR (j + 1)) (j + 1) hp (LibZpRing.zp_char (j + 1))
    (zp_noZD (j + 1) hp) (LibZpRing.zp_one_ne j) (LibFermat.fermat (j + 1) hp) f h

end LibPtFpPow

#print axioms LibPtFpPow.fixed_pow
#print axioms LibPtFpPow.zp_pow
