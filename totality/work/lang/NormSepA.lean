/-
  lang/NormSepA — a monic polynomial whose image is a product of split blocks with unit root differences is
  separable (LGL P2d-0, T4, separability of the shifted norm, abstract form). Let K be a field with a zero test,
  N ∈ K[x] monic of degree e + 1, φ : K → B a ring map into a ring with a zero test and 1 ≠ 0, and
      φ(N) = X_0 ⋯ X_(n−1)  in B[x],   X_k = Π_(j ≤ d)(x − β_(k,j))  (as chains, lang/ChainCat),
  with (d + 1) n = e + 1 and all differences of the flattened roots β units. Then, with h = firstN N (e + 1),
      N = h ++ [1]   and   A N + u N' = 1   for some A, u ∈ K[x].                                 (norm_sepA)
  Monicity of N need not be assumed: a ring map out of a field into a ring with 1 ≠ 0 is injective (phi_inj), so
  N is monic of degree (d + 1) n because φ(N) is (monic_refl, chain_monic, norm_sepB).
    norm_sepA, phi_zero, phi_inj, monic_refl, chain_monic, norm_sepB
  Lean 4 core plus lang/ChainSep, lang/ChainCat, lang/GoodT; proofs by hand (lib_ring), no axioms.
-/
import lang.ChainSep
import lang.ChainCat
import lang.GoodT

namespace NormSepA

open DetChain
open Found.Mot55 (RHom)
open Found.Mot57 (Ext ext_symm ext_trans)
open Found.Mot60 (ZTest PolT mk polRing mk_eq mk_val)
open PolQuotZ (Gm)
open ResEuclid (FieldT)
open HenselPoly (derivP)
open LinFacM (lin)
open SplitUnit (Unit)
open NormProd (prodT)
open MonicD (MonicD firstN monic_split len_firstN dsum monic_ext one_monic lin_monic prod_monic)
open Flatten (flat)
open ChainCat (flatQ flat_chain)

/-- **separability of a monic polynomial whose image splits into blocks with unit root differences.** -/
theorem norm_sepA {S B : Type} (K : CRing S) (F : FieldT K) (N : PolT K F.Z) (e : Nat) (hN : MonicD K N.1 (e + 1))
    (L : CRing B) (ZB : ZTest L) (φ : RHom K L) (h10 : L.one = L.zero → False)
    (n d : Nat) (β : Nat → Nat → B) (Q : Nat → Nat → List B) (X : Nat → PolT L ZB)
    (hc : ∀ k, k < n → ∀ j, j < d + 1 → Ext L (lin L (β k j) (Q k (j + 1))) (Q k j))
    (he : ∀ k, k < n → Ext L (Q k (d + 1)) [L.one])
    (h0 : ∀ k, k < n → Ext L (Q k 0) (X k).1)
    (hprod : Ext L (N.1.map φ.f) (prodT (polRing L ZB) n X).1)
    (hlen : dsum (d + 1) n = e + 1)
    (hdiff : ∀ a a', a < e + 1 → a' < e + 1 → a ≠ a' →
      Unit L (L.add (flat β (d + 1) n a') (L.neg (flat β (d + 1) n a)))) :
    N = Gm K F.Z (firstN K N.1 (e + 1)) ∧
    Exists fun A : PolT K F.Z => Exists fun u : PolT K F.Z =>
      (polRing K F.Z).add ((polRing K F.Z).mul A (Gm K F.Z (firstN K N.1 (e + 1))))
        ((polRing K F.Z).mul u (mk K F.Z (derivP K (firstN K N.1 (e + 1) ++ [K.one])))) = (polRing K F.Z).one := by
  have hs := monic_split K (e + 1) N.1 hN
  have hl := len_firstN K (e + 1) N.1
  have fc := flat_chain L ZB d n β Q X hc he h0
  rw [hlen] at fc
  refine ⟨(mk_val K F.Z N).symm.trans (mk_eq K F.Z _ _ hs), ?_⟩
  refine ChainSep.chain_sep K F (firstN K N.1 (e + 1)) e hl L φ h10 (flat β (d + 1) n) (flatQ L ZB d n Q X)
    ?_ ?_ ?_ ?_
  · rw [hl]
    exact fc.1
  · rw [hl]
    exact fc.2.1
  · exact ext_trans L _ _ _ fc.2.2 (ext_trans L _ _ _ (ext_symm L _ _ hprod) (FactorRoot.map_ext K L φ _ _ hs))
  · rw [hl]
    exact hdiff

/-- a ring map out of a field into a ring with 1 ≠ 0 kills only 0. -/
theorem phi_zero {S B : Type} (K : CRing S) (F : FieldT K) (L : CRing B) (φ : RHom K L) (h10 : L.one = L.zero → False)
    (a : S) (ha : φ.f a = L.zero) : a = K.zero := by
  cases GoodT.bcase (F.Z.isZ a) with
  | inl ht => exact F.Z.sound a ht
  | inr hf =>
    have hi := F.inv_mul a hf
    have e : L.one = L.zero := by
      rw [← φ.one, ← hi, φ.mul, ha]
      exact mul_zero L _
    exact absurd e h10

/-- **a ring map out of a field into a ring with 1 ≠ 0 is injective.** -/
theorem phi_inj {S B : Type} (K : CRing S) (F : FieldT K) (L : CRing B) (φ : RHom K L) (h10 : L.one = L.zero → False)
    (a b : S) (h : φ.f a = φ.f b) : a = b := by
  have h0 : φ.f (K.add a (K.neg b)) = L.zero := by
    rw [φ.add, φ.neg, h]
    exact L.add_neg _
  have z := phi_zero K F L φ h10 _ h0
  have e : a = K.add (K.add a (K.neg b)) b := by lib_ring
  rw [e, z]
  lib_ring

/-- monic of exact degree is reflected by such a map. -/
theorem monic_refl {S B : Type} (K : CRing S) (F : FieldT K) (L : CRing B) (φ : RHom K L) (h10 : L.one = L.zero → False)
    (N : List S) (e : Nat) (h : MonicD L (N.map φ.f) e) : MonicD K N e :=
  ⟨phi_inj K F L φ h10 _ _ ((FactorRoot.coef_mapH K L φ N e).symm.trans (h.1.trans φ.one.symm)),
   fun i hi => phi_inj K F L φ h10 _ _ ((FactorRoot.coef_mapH K L φ N i).symm.trans ((h.2 i hi).trans φ.zero.symm))⟩

/-- a chain of t linear factors ending in 1 is monic of degree t. -/
theorem chain_monic {R : Type} (K : CRing R) (β : Nat → R) (Q : Nat → List R) (D : Nat)
    (hc : ∀ j, j < D → Ext K (lin K (β j) (Q (j + 1))) (Q j)) (he : Ext K (Q D) [K.one]) :
    ∀ (t i : Nat), i + t = D → MonicD K (Q i) t
  | 0, i, h => by
    have h' : i = D := h
    rw [h']
    exact monic_ext K _ _ 0 (ext_symm K _ _ he) (one_monic K)
  | t + 1, i, h => by
    have hi : i < D := by
      rw [← h]
      exact Nat.lt_succ_of_le (Nat.le_add_right i t)
    exact monic_ext K _ _ (t + 1) (hc i hi)
      (lin_monic K (β i) (Q (i + 1)) t (chain_monic K β Q D hc he t (i + 1) ((SplitUnit.add_one_comm i t).trans h)))

/-- **norm_sepA without assuming N monic.** -/
theorem norm_sepB {S B : Type} (K : CRing S) (F : FieldT K) (N : PolT K F.Z) (e : Nat)
    (L : CRing B) (ZB : ZTest L) (φ : RHom K L) (h10 : L.one = L.zero → False)
    (n d : Nat) (β : Nat → Nat → B) (Q : Nat → Nat → List B) (X : Nat → PolT L ZB)
    (hc : ∀ k, k < n → ∀ j, j < d + 1 → Ext L (lin L (β k j) (Q k (j + 1))) (Q k j))
    (he : ∀ k, k < n → Ext L (Q k (d + 1)) [L.one])
    (h0 : ∀ k, k < n → Ext L (Q k 0) (X k).1)
    (hprod : Ext L (N.1.map φ.f) (prodT (polRing L ZB) n X).1)
    (hlen : dsum (d + 1) n = e + 1)
    (hdiff : ∀ a a', a < e + 1 → a' < e + 1 → a ≠ a' →
      Unit L (L.add (flat β (d + 1) n a') (L.neg (flat β (d + 1) n a)))) :
    N = Gm K F.Z (firstN K N.1 (e + 1)) ∧
    Exists fun A : PolT K F.Z => Exists fun u : PolT K F.Z =>
      (polRing K F.Z).add ((polRing K F.Z).mul A (Gm K F.Z (firstN K N.1 (e + 1))))
        ((polRing K F.Z).mul u (mk K F.Z (derivP K (firstN K N.1 (e + 1) ++ [K.one])))) = (polRing K F.Z).one := by
  have hm := prod_monic L ZB (d + 1) n X (fun k hk => monic_ext L _ _ (d + 1) (h0 k hk)
    (chain_monic L (β k) (Q k) (d + 1) (hc k hk) (he k hk) (d + 1) 0 (Nat.zero_add _)))
  rw [hlen] at hm
  exact norm_sepA K F N e (monic_refl K F L φ h10 N.1 (e + 1) (monic_ext L _ _ (e + 1) (ext_symm L _ _ hprod) hm))
    L ZB φ h10 n d β Q X hc he h0 hprod hlen hdiff

end NormSepA

#print axioms NormSepA.norm_sepA
#print axioms NormSepA.phi_zero
#print axioms NormSepA.phi_inj
#print axioms NormSepA.monic_refl
#print axioms NormSepA.chain_monic
#print axioms NormSepA.norm_sepB
