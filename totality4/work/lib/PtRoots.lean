/-
  lib/PtRoots.lean — T46 shared library: distinct roots of a polynomial in the polynomial ring Pt K of
  lib/PolyCRing, over a commutative ring without zero divisors:
    prodLin l            Π_{a ∈ l} (x − a)
    evP_linT_at          (x − a)(b) = b − a
    sub_ne               b ≠ a  ⇒  b − a ≠ 0
    roots_prod           l distinct, every a ∈ l a root of f  ⇒  f = Π_{a ∈ l} (x − a) · g
    evP_prodLin          Π (x − a) vanishes at each a ∈ l
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PtDomain

namespace LibPtRoots
open DetChain LibRing LibPoly LibSylvRes LibResCoprime LibPolyNorm LibPolyCRing LibPolyEv LibPtFactor

variable {R : Type} [DecidableEq R] (K : CRing R)

/-- Π_{a ∈ l} (x − a). -/
def prodLin : List R → Pt K
  | [] => (polyR K).one
  | a :: l => (polyR K).mul (linT K a) (prodLin l)

theorem evP_linT_at (a b : R) : evP K b (linT K a) = K.add b (K.neg a) := by
  show evP K b ((polyR K).add (Xp K) ((polyR K).neg (Cp K a))) = _
  rw [evP_add, evP_neg, evP_X, evP_C]

omit [DecidableEq R] in
theorem sub_ne (a b : R) (h : b ≠ a) : K.add b (K.neg a) ≠ K.zero := fun h0 => h (by
  have e : b = K.add (K.add b (K.neg a)) a := by lib_ring
  rw [e, h0]; lib_ring)

/-- **Distinct roots give the factor Π (x − a).** -/
theorem roots_prod (hK : NoZD K) : ∀ l : List R, Dist l → ∀ f : Pt K,
    (∀ a, a ∈ l → evP K a f = K.zero) → ∃ g : Pt K, f = (polyR K).mul (prodLin K l) g
  | [], _, f, _ => ⟨f, by show f = (polyR K).mul (polyR K).one f; lib_ring⟩
  | a :: l, hd, f, hr => by
    cases factor_thm K a f (hr a (List.Mem.head l)) with
    | intro g hg =>
      have hgr : ∀ b, b ∈ l → evP K b g = K.zero := fun b hb => by
        have h1 := hr b (List.Mem.tail a hb)
        rw [hg, evP_mul, evP_linT_at] at h1
        cases hK _ _ h1 with
        | inl h2 => exact absurd h2 (sub_ne K a b (hd.1 b hb))
        | inr h2 => exact h2
      cases roots_prod hK l hd.2 g hgr with
      | intro h hh =>
        exact ⟨h, by rw [hg, hh]; show _ = (polyR K).mul ((polyR K).mul (linT K a) (prodLin K l)) h; lib_ring⟩

theorem evP_prodLin : ∀ (l : List R) (a : R), a ∈ l → evP K a (prodLin K l) = K.zero
  | b :: l, a, hm => by
    show evP K a ((polyR K).mul (linT K b) (prodLin K l)) = K.zero
    cases hm with
    | head => rw [evP_mul, evP_linT]; lib_ring
    | tail _ h => rw [evP_mul, evP_prodLin l a h]; lib_ring

end LibPtRoots

#print axioms LibPtRoots.evP_linT_at
#print axioms LibPtRoots.sub_ne
#print axioms LibPtRoots.roots_prod
#print axioms LibPtRoots.evP_prodLin
