/-
  lib/PtMap.lean — T46 shared library: change of coefficient ring. A map φ : R → S preserving +, ·, −, 0, 1
  induces a ring homomorphism between the polynomial rings of lib/PolyCRing:
    conv_hom             φ (Σ a_i b_(T−i)) = Σ φ(a_i) φ(b_(T−i))
    mapT φ f             coefficientwise image, in normal form
    cf_mapT              coefficients of mapT
    mapT_add, mapT_mul, mapT_neg, mapT_zero, mapT_one, mapT_X, mapT_C     ring map
    ev_map, evP_mapT     φ (f(x)) = (φ f)(φ x)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PtFusionDemo
import lib.ResMap

namespace LibPtMap
open DetChain LibRing LibPoly LibSylvRes LibSylvScal LibCfMul LibCfRing LibResCoprime LibPolyNorm LibPolyCRing
  LibPolyEv LibConvAnti LibPtDivMonic

variable {R S : Type} [DecidableEq R] [DecidableEq S] (K : CRing R) (L : CRing S) (φ : R → S)
  (hadd : ∀ a b, φ (K.add a b) = L.add (φ a) (φ b)) (hmul : ∀ a b, φ (K.mul a b) = L.mul (φ a) (φ b))
  (hneg : ∀ a, φ (K.neg a) = L.neg (φ a)) (hzero : φ K.zero = L.zero) (hone : φ K.one = L.one)

include hadd hmul in
omit [DecidableEq R] [DecidableEq S] in
theorem conv_hom : ∀ (T : Nat) (c h : Nat → R) (c' h' : Nat → S), (∀ i, c' i = φ (c i)) → (∀ i, h' i = φ (h i)) →
    conv L c' h' T = φ (conv K c h T)
  | 0, c, h, c', h', hc, hh => by
    show L.mul (c' 0) (h' 0) = φ (K.mul (c 0) (h 0))
    rw [hmul, hc 0, hh 0]
  | T + 1, c, h, c', h', hc, hh => by
    show L.add (L.mul (c' 0) (h' (T + 1))) (conv L (fun i => c' (i + 1)) h' T)
      = φ (K.add (K.mul (c 0) (h (T + 1))) (conv K (fun i => c (i + 1)) h T))
    rw [hadd, hmul, hc 0, hh (T + 1), conv_hom T (fun i => c (i + 1)) h (fun i => c' (i + 1)) h' (fun i => hc (i + 1)) hh]

/-- Coefficientwise image. -/
def mapT (f : Pt K) : Pt L := emb L (f.1.map φ)

include hzero in
theorem cf_mapT (f : Pt K) (j : Nat) : cf L (mapT K L φ f).1 j = φ (cf K f.1 j) := by
  show cf L (emb L (f.1.map φ)).1 j = _
  rw [val_emb, LibResMap.cf_map K L φ hzero]

include hadd hzero in
theorem mapT_add (f g : Pt K) : mapT K L φ ((polyR K).add f g) = (polyR L).add (mapT K L φ f) (mapT K L φ g) :=
  emb_ext L _ _ (fun j => by
    rw [LibResMap.cf_map K L φ hzero, cf_addT, hadd, cf_addP, cf_mapT K L φ hzero, cf_mapT K L φ hzero])

include hadd hmul hzero in
theorem mapT_mul (f g : Pt K) : mapT K L φ ((polyR K).mul f g) = (polyR L).mul (mapT K L φ f) (mapT K L φ g) :=
  emb_ext L _ _ (fun j => by
    rw [LibResMap.cf_map K L φ hzero]
    show φ (cf K (emb K (mulP K f.1 g.1)).1 j) = _
    rw [val_emb, cf_mulP_conv, cf_mulP_conv]
    exact (conv_hom K L φ hadd hmul j _ _ _ _ (fun i => cf_mapT K L φ hzero f i)
      (fun i => cf_mapT K L φ hzero g i)).symm)

include hneg hzero in
theorem mapT_neg (f : Pt K) : mapT K L φ ((polyR K).neg f) = (polyR L).neg (mapT K L φ f) :=
  emb_ext L _ _ (fun j => by
    rw [LibResMap.cf_map K L φ hzero, cf_negT, hneg, cf_mulC, cf_mapT K L φ hzero]
    show _ = L.mul (L.neg L.one) _
    show L.neg (φ (cf K f.1 j)) = L.mul (L.neg L.one) (φ (cf K f.1 j)); lib_ring)

theorem mapT_zero : mapT K L φ (polyR K).zero = (polyR L).zero := rfl

include hzero hone in
theorem mapT_one : mapT K L φ (polyR K).one = (polyR L).one :=
  emb_ext L _ _ (fun j => by
    rw [LibResMap.cf_map K L φ hzero]
    show φ (cf K (emb K [K.one]).1 j) = _
    rw [val_emb]
    cases j with
    | zero => exact hone
    | succ j => exact hzero)

include hzero hone in
theorem mapT_X : mapT K L φ (Xp K) = Xp L :=
  emb_ext L _ _ (fun j => by
    rw [LibResMap.cf_map K L φ hzero]
    show φ (cf K (emb K [K.zero, K.one]).1 j) = cf L [L.zero, L.one] j
    rw [val_emb]
    cases j with
    | zero => exact hzero
    | succ j =>
      cases j with
      | zero => exact hone
      | succ j => exact hzero)

include hzero in
theorem mapT_C (c : R) : mapT K L φ (Cp K c) = Cp L (φ c) :=
  emb_ext L _ _ (fun j => by
    rw [LibResMap.cf_map K L φ hzero]
    show φ (cf K (emb K [c]).1 j) = cf L [φ c] j
    rw [val_emb]
    cases j with
    | zero => rfl
    | succ j => exact hzero)

include hadd hmul hzero in
omit [DecidableEq R] [DecidableEq S] in
theorem ev_map (x : R) : ∀ l : List R, ev L (l.map φ) (φ x) = φ (ev K l x)
  | [] => hzero.symm
  | c :: l => by
    show L.add (φ c) (L.mul (φ x) (ev L (l.map φ) (φ x))) = φ (K.add c (K.mul x (ev K l x)))
    rw [ev_map x l, hadd, hmul]

include hadd hmul hzero in
/-- **φ (f(x)) = (φ f)(φ x).** -/
theorem evP_mapT (x : R) (f : Pt K) : evP L (φ x) (mapT K L φ f) = φ (evP K x f) := by
  show evP L (φ x) (emb L (f.1.map φ)) = _
  rw [evP_emb, ev_map K L φ hadd hmul hzero]; rfl

end LibPtMap

#print axioms LibPtMap.conv_hom
#print axioms LibPtMap.cf_mapT
#print axioms LibPtMap.mapT_add
#print axioms LibPtMap.mapT_mul
#print axioms LibPtMap.mapT_neg
#print axioms LibPtMap.mapT_zero
#print axioms LibPtMap.mapT_one
#print axioms LibPtMap.mapT_X
#print axioms LibPtMap.mapT_C
#print axioms LibPtMap.ev_map
#print axioms LibPtMap.evP_mapT
