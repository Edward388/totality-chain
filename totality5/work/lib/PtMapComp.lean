/-
  lib/PtMapComp.lean — T46 shared library: change of coefficient ring (lib/PtMap) commutes with
  composition and with the derivative:
    phi_castN            φ (castN n) = castN n
    mapT_emb             mapT (emb l) = emb (φ l)
    mapT_compT           φ (f ∘ q) = (φ f) ∘ (φ q)
    mapT_derT            φ (f') = (φ f)'
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PtMap

namespace LibPtMapComp
open DetChain LibRing LibPoly LibSylvRes LibResCoprime LibPolyNorm LibPolyCRing LibPolyEv LibPtComp LibPtDer
  LibPtDomain LibPtCompMonic LibPtMap LibPolyDer LibDerMul

variable {R S : Type} [DecidableEq R] [DecidableEq S] (K : CRing R) (L : CRing S) (φ : R → S)
  (hadd : ∀ a b, φ (K.add a b) = L.add (φ a) (φ b)) (hmul : ∀ a b, φ (K.mul a b) = L.mul (φ a) (φ b))
  (hneg : ∀ a, φ (K.neg a) = L.neg (φ a)) (hzero : φ K.zero = L.zero) (hone : φ K.one = L.one)

include hadd hzero hone in
omit [DecidableEq R] [DecidableEq S] in
theorem phi_castN : ∀ n : Nat, φ (castN K n) = castN L n
  | 0 => hzero
  | n + 1 => by
    show φ (K.add K.one (castN K n)) = L.add L.one (castN L n)
    rw [hadd, hone, phi_castN n]

include hzero in
theorem mapT_emb (l : List R) : mapT K L φ (emb K l) = emb L (l.map φ) :=
  emb_ext L _ _ (fun j => by
    rw [LibResMap.cf_map K L φ hzero, LibResMap.cf_map K L φ hzero, val_emb])

include hadd hmul hzero in
theorem mapT_comp_list (q : Pt K) : ∀ l : List R,
    mapT K L φ (compT K q (emb K l)) = compT L (mapT K L φ q) (emb L (l.map φ))
  | [] => rfl
  | c :: p => by
    rw [compT_cons, mapT_add K L φ hadd hzero, mapT_C K L φ hzero, mapT_mul K L φ hadd hmul hzero,
      mapT_comp_list q p]
    show _ = compT L (mapT K L φ q) (emb L (φ c :: p.map φ))
    rw [compT_cons]

include hadd hmul hzero in
/-- **φ (f ∘ q) = (φ f) ∘ (φ q).** -/
theorem mapT_compT (q f : Pt K) : mapT K L φ (compT K q f) = compT L (mapT K L φ q) (mapT K L φ f) := by
  rw [← emb_self K f, mapT_comp_list K L φ hadd hmul hzero q f.1, mapT_emb K L φ hzero]

include hadd hmul hzero hone in
/-- **φ (f') = (φ f)'.** -/
theorem mapT_derT (f : Pt K) : mapT K L φ (derT K f) = derT L (mapT K L φ f) :=
  emb_ext L _ _ (fun j => by
    rw [LibResMap.cf_map K L φ hzero]
    show φ (cf K (emb K (der K f.1)).1 j) = cf L (der L (mapT K L φ f).1) j
    rw [val_emb, cf_der, cf_der, hmul, phi_castN K L φ hadd hzero hone, cf_mapT K L φ hzero])

end LibPtMapComp

#print axioms LibPtMapComp.phi_castN
#print axioms LibPtMapComp.mapT_emb
#print axioms LibPtMapComp.mapT_comp_list
#print axioms LibPtMapComp.mapT_compT
#print axioms LibPtMapComp.mapT_derT
