/-
  lib/PtMapMonic.lean — T46 shared library: monic polynomials and linear factors under a change of
  coefficient ring φ : R → S (lib/PtMap):
    monic_map            Monic n f  ⇒  Monic n (φ f)
    len_map_monic        1 ≠ 0 in S: φ f keeps the length n + 1 of a monic f of degree n
    mapT_linT            φ (x − a) = x − φ a
    mapT_prodLin         φ (Π_{a ∈ l} (x − a)) = Π_{a ∈ l} (x − φ a)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PtMapDvd

namespace LibPtMapMonic
open DetChain LibRing LibPoly LibSylvRes LibResCoprime LibPolyNorm LibPolyCRing LibPolyEv LibPtFactor LibPtRoots
  LibPtRootBound LibPtDivUnique LibPtMonicProd LibPtMap

variable {R S : Type} [DecidableEq R] [DecidableEq S] (K : CRing R) (L : CRing S) (φ : R → S)
  (hadd : ∀ a b, φ (K.add a b) = L.add (φ a) (φ b)) (hmul : ∀ a b, φ (K.mul a b) = L.mul (φ a) (φ b))
  (hneg : ∀ a, φ (K.neg a) = L.neg (φ a)) (hzero : φ K.zero = L.zero) (hone : φ K.one = L.one)

include hzero hone in
theorem monic_map (n : Nat) (f : Pt K) (h : Monic K n f) : Monic L n (mapT K L φ f) :=
  ⟨by rw [cf_mapT K L φ hzero, h.1, hone], fun j hj => by rw [cf_mapT K L φ hzero, h.2 j hj, hzero]⟩

include hzero hone in
theorem len_map_monic (h10 : L.one ≠ L.zero) (n : Nat) (f : Pt K) (h : Monic K n f) :
    (mapT K L φ f).1.length = n + 1 :=
  len_monic L h10 _ n (monic_map K L φ hzero hone n f h).1 (monic_map K L φ hzero hone n f h).2

include hadd hneg hzero hone in
theorem mapT_linT (a : R) : mapT K L φ (linT K a) = linT L (φ a) := by
  show mapT K L φ ((polyR K).add (Xp K) ((polyR K).neg (Cp K a))) = (polyR L).add (Xp L) ((polyR L).neg (Cp L (φ a)))
  rw [mapT_add K L φ hadd hzero, mapT_neg K L φ hneg hzero, mapT_X K L φ hzero hone, mapT_C K L φ hzero]

include hadd hmul hneg hzero hone in
/-- **φ (Π (x − a)) = Π (x − φ a).** -/
theorem mapT_prodLin : ∀ l : List R, mapT K L φ (prodLin K l) = prodLin L (l.map φ)
  | [] => mapT_one K L φ hzero hone
  | a :: l => by
    show mapT K L φ ((polyR K).mul (linT K a) (prodLin K l)) = (polyR L).mul (linT L (φ a)) (prodLin L (l.map φ))
    rw [mapT_mul K L φ hadd hmul hzero, mapT_linT K L φ hadd hneg hzero hone, mapT_prodLin l]

end LibPtMapMonic

#print axioms LibPtMapMonic.monic_map
#print axioms LibPtMapMonic.len_map_monic
#print axioms LibPtMapMonic.mapT_linT
#print axioms LibPtMapMonic.mapT_prodLin
