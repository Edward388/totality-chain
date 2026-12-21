/-
  lib/TrPRoots.lean — T46 shared library: few elements have trace 0 (no zero divisors, characteristic p = k+1 ≥ 2):
    trace_roots_bound   distinct a ∈ L all with Tr_(e+1)(a) = 0 ⇒ |L| ≤ p^e
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TrP

namespace LibTrPRoots
open DetChain LibRing LibPolyCRing LibPolyEv LibPtMonicProd LibASFrob LibTrP

variable {R : Type} [DecidableEq R] (K : CRing R) (k : Nat) (hp : LibZp.Prime1 k) (hc : castN K (k + 1) = K.zero)

include hp hc in
theorem trace_roots_bound (hK : NoZD K) (h10 : K.one ≠ K.zero) (k' : Nat) (hk : k = k' + 1) (e : Nat)
    (L : List R) (hd : LibPoly.Dist L) (hr : ∀ a, a ∈ L → trc K k a (e + 1) = K.zero) : L.length ≤ (k + 1) ^ e := by
  have hm := monic_TrP K k h10 k' hk e
  have hlen := LibPtDivUnique.len_monic K h10 (TrP K k (e + 1)) _ hm.1 hm.2
  have hb := LibPtRootBound.root_bound K hK h10 (TrP K k (e + 1)) (LibPtGcdMonic.monic_ne_zero K h10 _ _ hm) L hd
    (fun a ha => by rw [evP_TrP, ← LibConjSum.trc_conjSum K k hp hc]; exact hr a ha)
  rw [hlen] at hb
  exact Nat.le_of_succ_le_succ hb

end LibTrPRoots

#print axioms LibTrPRoots.trace_roots_bound
