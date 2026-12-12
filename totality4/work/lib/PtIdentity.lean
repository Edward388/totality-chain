/-
  lib/PtIdentity.lean — T46 shared library: the identity principle for polynomials over a commutative ring
  without zero divisors and with 1 ≠ 0 (lengths of normal forms are deg + 1):
    zero_of_roots        length f ≤ |l|, l distinct roots of f  ⇒  f = 0
    eq_of_agree          length f, length g ≤ |l|, f = g on the distinct points l  ⇒  f = g
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PtSmallLen

namespace LibPtIdentity
open DetChain LibRing LibPoly LibSylvRes LibResCoprime LibPolyNorm LibPolyCRing LibPolyEv LibPtRootBound
  LibPtSmallLen

variable {R : Type} [DecidableEq R] (K : CRing R)

/-- **Few coefficients, many roots ⇒ zero.** -/
theorem zero_of_roots (hK : NoZD K) (h10 : K.one ≠ K.zero) (f : Pt K) (l : List R) (hd : Dist l)
    (hlen : f.1.length ≤ l.length) (hr : ∀ a, a ∈ l → evP K a f = K.zero) : f = (polyR K).zero := by
  cases hf : f.1 with
  | nil => exact Subtype.ext hf
  | cons c t =>
    have hne : f ≠ (polyR K).zero := fun h0 => by rw [h0] at hf; exact nomatch hf
    exact absurd (Nat.lt_of_lt_of_le (root_bound K hK h10 f hne l hd hr) hlen) (Nat.lt_irrefl _)

/-- **Polynomials agreeing on enough points are equal.** -/
theorem eq_of_agree (hK : NoZD K) (h10 : K.one ≠ K.zero) (f g : Pt K) (l : List R) (hd : Dist l)
    (hf : f.1.length ≤ l.length) (hg : g.1.length ≤ l.length) (he : ∀ a, a ∈ l → evP K a f = evP K a g) :
    f = g := by
  have h0 := zero_of_roots K hK h10 ((polyR K).add f ((polyR K).neg g)) l hd (len_sub_le K _ f g hf hg)
    (fun a ha => by rw [evP_add, evP_neg, he a ha]; lib_ring)
  have t : f = (polyR K).add ((polyR K).add f ((polyR K).neg g)) g := by lib_ring
  rw [t, h0]; lib_ring

end LibPtIdentity

#print axioms LibPtIdentity.zero_of_roots
#print axioms LibPtIdentity.eq_of_agree
