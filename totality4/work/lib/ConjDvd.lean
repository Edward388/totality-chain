/-
  lib/ConjDvd.lean — T46 shared library: with distinct conjugates the conjugate polynomial P_c divides every
  polynomial with Frobenius-fixed coefficients that has c as a root, and divides x^(p^e) − x when c^(p^e) = c
  (no zero divisors, characteristic p):
    conj_dvd      Dist (conjL c e), coefficients of f fixed, f(c) = 0 ⇒ f = P_c · g
    conj_dvd_xq   Dist (conjL c e), c^(p^e) = c ⇒ x^(p^e) − x = P_c · g
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ConjDist

namespace LibConjDvd
open DetChain LibRing LibPolyCRing LibPolyEv LibPtFrob LibConjList LibConjPoly

variable {R : Type} [DecidableEq R] (K : CRing R) (k : Nat) (hp : LibZp.Prime1 k) (hc : castN K (k + 1) = K.zero)

include hp hc in
/-- **P_c divides every Frobenius-fixed polynomial vanishing at c.** -/
theorem conj_dvd (hK : NoZD K) (c : R) (e : Nat) (hD : LibPoly.Dist (conjL K k c e)) (f : Pt K)
    (hf : ∀ j, fr K k (LibSylvRes.cf K f.1 j) = LibSylvRes.cf K f.1 j) (h : evP K c f = K.zero) :
    ∃ g : Pt K, f = (polyR K).mul (conjP K k c e) g :=
  LibPtRoots.roots_prod K hK (conjL K k c e) hD f (fun a ha =>
    match LibConjRoots.mem_conjL K k e c a ha with
    | ⟨j, _, haj⟩ => by rw [haj]; exact LibPtFrobRoot.frob_root_iter K k hp hc f hf c h j)

/-- **P_c divides x^(p^e) − x.** -/
theorem conj_dvd_xq (hK : NoZD K) (c : R) (e : Nat) (hD : LibPoly.Dist (conjL K k c e))
    (h : pw K c ((k + 1) ^ e) = c) :
    ∃ g : Pt K, LibPtXpX.xpx K ((k + 1) ^ e) = (polyR K).mul (conjP K k c e) g :=
  LibPtRoots.roots_prod K hK (conjL K k c e) hD _ (fun a ha =>
    match LibConjRoots.mem_conjL K k e c a ha with
    | ⟨j, _, haj⟩ => by
      rw [haj, LibPtXpX.evP_xpx, LibNormFixedFp.pw_comm, h]
      generalize pw K c ((k + 1) ^ j) = u; lib_ring)

end LibConjDvd

#print axioms LibConjDvd.conj_dvd
#print axioms LibConjDvd.conj_dvd_xq
