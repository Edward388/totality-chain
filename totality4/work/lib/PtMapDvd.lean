/-
  lib/PtMapDvd.lean — T46 shared library: divisibility, coprimality and roots under a change of
  coefficient ring φ : R → S (lib/PtMap), e.g. reduction modulo p:
    pdvd_map             f | g  ⇒  φ f | φ g
    coprime_map          u f + v g = 1  ⇒  (φ u)(φ f) + (φ v)(φ g) = 1
    root_map             f(a) = 0  ⇒  (φ f)(φ a) = 0
    sqfree_map           u f + v f' = 1  ⇒  the same holds for φ f and (φ f)'
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PtMapComp

namespace LibPtMapDvd
open DetChain LibRing LibPoly LibSylvRes LibResCoprime LibPolyNorm LibPolyCRing LibPolyEv LibPtDer LibPtBezout
  LibPtMap LibPtMapComp

variable {R S : Type} [DecidableEq R] [DecidableEq S] (K : CRing R) (L : CRing S) (φ : R → S)
  (hadd : ∀ a b, φ (K.add a b) = L.add (φ a) (φ b)) (hmul : ∀ a b, φ (K.mul a b) = L.mul (φ a) (φ b))
  (hneg : ∀ a, φ (K.neg a) = L.neg (φ a)) (hzero : φ K.zero = L.zero) (hone : φ K.one = L.one)

include hadd hmul hzero in
theorem pdvd_map (f g : Pt K) (h : PDvd K f g) : PDvd L (mapT K L φ f) (mapT K L φ g) := by
  cases h with
  | intro c hc => exact ⟨mapT K L φ c, by rw [hc, mapT_mul K L φ hadd hmul hzero]⟩

include hadd hmul hzero hone in
theorem coprime_map (u v f g : Pt K) (e : (polyR K).add ((polyR K).mul u f) ((polyR K).mul v g) = (polyR K).one) :
    (polyR L).add ((polyR L).mul (mapT K L φ u) (mapT K L φ f)) ((polyR L).mul (mapT K L φ v) (mapT K L φ g))
      = (polyR L).one := by
  rw [← mapT_mul K L φ hadd hmul hzero, ← mapT_mul K L φ hadd hmul hzero, ← mapT_add K L φ hadd hzero, e,
    mapT_one K L φ hzero hone]

include hadd hmul hzero in
theorem root_map (a : R) (f : Pt K) (h : evP K a f = K.zero) : evP L (φ a) (mapT K L φ f) = L.zero := by
  rw [evP_mapT K L φ hadd hmul hzero, h, hzero]

include hadd hmul hzero hone in
/-- **Square-freeness (as a Bézout identity with f') is preserved.** -/
theorem sqfree_map (u v f : Pt K) (e : (polyR K).add ((polyR K).mul u f) ((polyR K).mul v (derT K f)) = (polyR K).one) :
    (polyR L).add ((polyR L).mul (mapT K L φ u) (mapT K L φ f)) ((polyR L).mul (mapT K L φ v) (derT L (mapT K L φ f)))
      = (polyR L).one := by
  rw [← mapT_derT K L φ hadd hmul hzero hone]
  exact coprime_map K L φ hadd hmul hzero hone u v f (derT K f) e

end LibPtMapDvd

#print axioms LibPtMapDvd.pdvd_map
#print axioms LibPtMapDvd.coprime_map
#print axioms LibPtMapDvd.root_map
#print axioms LibPtMapDvd.sqfree_map
