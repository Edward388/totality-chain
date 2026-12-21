/-
  lib/PtXpXDvd.lean — T46 shared library: x^p − x divides x^(p^e) − x over a ring of characteristic p without
  zero divisors (1 ≠ 0): every element of the prime field is a root of x^(p^e) − x and the roots are distinct.
    fpl_roots_xqx   castN i is a root of x^(p^e) − x
    xpx_dvd_xqx     x^p − x | x^(p^e) − x
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PtXqX

namespace LibPtXpXDvd
open DetChain LibRing LibPoly LibPolyCRing LibPolyEv LibPtRoots LibCastNChar LibPtXpX

variable {R : Type} [DecidableEq R] (K : CRing R) (k : Nat) (hp : LibZp.Prime1 k) (hc : castN K (k + 1) = K.zero)

include hp hc in
theorem fpl_roots_xqx (e : Nat) (a : R) (ha : a ∈ fpl K (k + 1)) : evP K a (xpx K ((k + 1) ^ e)) = K.zero := by
  obtain ⟨i, _, h⟩ := mem_fpl K (k + 1) a ha
  rw [h]; exact LibPtXqX.root_of_fix K k e _ (LibFixSubring.fix_castN K k hp hc e i)

include hp hc in
/-- **x^p − x divides x^(p^e) − x.** -/
theorem xpx_dvd_xqx (hK : NoZD K) (h10 : K.one ≠ K.zero) (e : Nat) :
    LibPtBezout.PDvd K (xpx K (k + 1)) (xpx K ((k + 1) ^ e)) := by
  obtain ⟨g, hg⟩ := roots_prod K hK (fpl K (k + 1)) (dist_fpl K k hc hp h10 (k + 1) (Nat.le_refl _))
    (xpx K ((k + 1) ^ e)) (fpl_roots_xqx K k hp hc e)
  exact ⟨g, by rw [hg, xpx_split K k hp hc hK h10]⟩

end LibPtXpXDvd

#print axioms LibPtXpXDvd.fpl_roots_xqx
#print axioms LibPtXpXDvd.xpx_dvd_xqx
