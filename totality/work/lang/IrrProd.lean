/-
  lang/IrrProd — complete factorization into irreducible monics over a good field (LGL P2d-0, T4, Tr21a: toward the
  primitive element). Over a good field K (GoodField.Good):
      p = D Q, p monic of degree n, D monic of degree e + 1  ⇒  Q may be taken monic of degree k, k + e + 1 = n;
                                                                                                    (cofactor_gen)
      f monic separable  ⇒  f = H_1 ⋯ H_r with every H_i monic of positive degree and irreducible;  (fac_all)
      a ring map into a domain that kills ∏ H_i at θ kills some H_i at θ.                          (root_of_prod)
    prodP, cofactor_gen, nil_false, one_of_monic0, fac_all, root_of_prod
  Lean 4 core plus lang/SplitField; proofs by hand (lib_ring), no axioms.
-/
import lang.SplitField

namespace IrrProd

open DetChain
open Found.Mot55 (RHom)
open Found.Mot57 (coef Ext ext_symm ext_trans)
open Found.Mot58 (scal mulR coef_scal)
open Found.Mot60 (ZTest PolT mk polRing mk_eq mk_val)
open HenselDeg (mk_mul mk_scal ext_of_mk)
open ResEuclid (FieldT topNZ)
open MonicD (MonicD)
open DerProd (Sep)

/-- the product of a list in polRing. -/
def prodP {T : Type} (L : CRing T) (Z : ZTest L) : List (PolT L Z) → PolT L Z
  | [] => (polRing L Z).one
  | H :: Hs => (polRing L Z).mul H (prodP L Z Hs)

/-- **p = D Q with p, D monic ⇒ Q monic of the complementary degree.** -/
theorem cofactor_gen {T : Type} (L : CRing T) (FL : FieldT L) (h10 : L.one = L.zero → False) (p Dl : List T)
    (e : Nat) (hD : MonicD L Dl (e + 1)) (Q : PolT L FL.Z) (n : Nat) (hp : MonicD L p n)
    (h : mk L FL.Z p = (polRing L FL.Z).mul (mk L FL.Z Dl) Q) :
    Exists fun q' : List T => Exists fun k : Nat => MonicD L q' k ∧ k + (e + 1) = n ∧
      mk L FL.Z p = (polRing L FL.Z).mul (mk L FL.Z Dl) (mk L FL.Z q') := by
  cases ht : topNZ L FL Q.1 with
  | none =>
    exfalso
    have e0 := ResEuclid.topNZ_none L FL Q.1 ht
    have hQ : Q = (polRing L FL.Z).zero :=
      (mk_val L FL.Z Q).symm.trans ((mk_eq L FL.Z _ _ e0).trans (mk_val L FL.Z (polRing L FL.Z).zero))
    rw [hQ] at h
    exact SplitField.monic_nz L h10 FL.Z p n hp (h.trans (by lib_ring))
  | some bc =>
    have hn := MonicNorm.norm_eq L FL Q bc ht
    have hm := MonicNorm.monic_norm L FL Q.1 bc ht
    have hP := MonicD.mul_monic L (scal L (FL.inv bc.2) Q.1) bc.1.length hm (e + 1) Dl hD
    have e3 : mk L FL.Z p = mk L FL.Z (scal L bc.2 (mulR L Dl (scal L (FL.inv bc.2) Q.1))) :=
      (h.trans (congrArg (fun t => (polRing L FL.Z).mul (mk L FL.Z Dl) t) hn)).trans (by
        rw [mk_scal, mk_scal, mk_mul, mk_scal]
        lib_ring)
    obtain ⟨hk, hd⟩ := SplitField.top_one_gen L h10 _ _ _ _ _ hP hp (ext_of_mk L FL.Z _ _ e3)
    refine ⟨scal L (FL.inv bc.2) Q.1, bc.1.length, hm, (FTAChain.nadd_comm _ _).trans hd, ?_⟩
    refine (h.trans (congrArg (fun t => (polRing L FL.Z).mul (mk L FL.Z Dl) t) hn)).trans ?_
    rw [hk]
    have e1 : mk L FL.Z [L.one] = (polRing L FL.Z).one := rfl
    rw [e1]
    lib_ring

/-- nothing is a member of the empty list. -/
theorem nil_false {α : Type} (a : α) (h : List.Mem a []) : False := by
  cases h

/-- a monic list of degree 0 is 1. -/
theorem one_of_monic0 {S : Type} (K : CRing S) (Z : ZTest K) (f : List S) (hf : MonicD K f 0) :
    mk K Z f = (polRing K Z).one :=
  mk_eq K Z _ _ (fun i => match i with
    | 0 => hf.1
    | j + 1 => hf.2 (j + 1) (Nat.succ_pos j))

/-- **complete factorization of a separable monic polynomial into irreducible monics.** -/
theorem fac_all {S : Type} (K : CRing S) (F : FieldT K) (hG : GoodField.Good K F) :
    ∀ (N : Nat) (f : List S) (n : Nat), n ≤ N → MonicD K f n → Sep K f →
    Exists fun Hs : List (PolT K F.Z) =>
      (∀ H, H ∈ Hs → Exists fun e : Nat => MonicD K H.1 (e + 1) ∧ LibIrrDomain.Irr (polRing K F.Z) H) ∧
      mk K F.Z f = prodP K F.Z Hs
  | _, f, 0, _, hf, _ => Exists.intro [] (And.intro (fun H h => (nil_false H h).elim) (one_of_monic0 K F.Z f hf))
  | 0, _, _ + 1, hn, _, _ => absurd hn (Nat.not_succ_le_zero _)
  | N + 1, f, n + 1, hn, hf, hs => by
    obtain ⟨A, u, hA⟩ := hs
    obtain ⟨D, e', hD, hirr, W, hW⟩ := hG.2.2.2.2 f n hf A u hA
    have hW' : mk K F.Z f = (polRing K F.Z).mul (mk K F.Z D.1) W := by
      rw [mk_val K F.Z D]
      exact hW
    obtain ⟨q', k, hq', hk, hfq⟩ := cofactor_gen K F hG.2.1 f D.1 e' hD W (n + 1) hf hW'
    have hkN : k ≤ N := by
      have e1 : k + e' = n := Nat.succ.inj ((FTAChain.nadd_assoc k e' 1).symm.trans hk)
      exact Nat.le_trans (Nat.le_trans (Nat.le_add_right k e') (Nat.le_of_eq e1)) (Nat.le_of_succ_le_succ hn)
    have hsq := DerProd.sep_factor K F.Z f D.1 q' ⟨A, u, hA⟩ hfq
    obtain ⟨Hs, hHs, hprod⟩ := fac_all K F hG N q' k hkN hq' hsq
    refine ⟨D :: Hs, fun H hH => ?_, ?_⟩
    · cases hH with
      | head => exact ⟨e', hD, hirr⟩
      | tail _ h2 => exact hHs H h2
    · show mk K F.Z f = (polRing K F.Z).mul D (prodP K F.Z Hs)
      rw [hfq, hprod, mk_val K F.Z D]

/-- **a root of a product (in a domain) is a root of a factor.** -/
theorem root_of_prod {S T : Type} (K : CRing S) (L : CRing T) (φ : RHom K L) (Z : ZTest K) (θ : T)
    (h10 : L.one = L.zero → False) (hL : NoZD L) : ∀ Hs : List (PolT K Z),
    FactorRoot.EV K L φ Z θ (prodP K Z Hs) = L.zero →
    Exists fun H : PolT K Z => H ∈ Hs ∧ FactorRoot.EV K L φ Z θ H = L.zero
  | [], h => by
    have e : FactorRoot.EV K L φ Z θ (mk K Z [K.one]) = L.zero := h
    rw [FactorRoot.EV_C, φ.one] at e
    exact (h10 e).elim
  | H :: Hs, h => by
    have e : FactorRoot.EV K L φ Z θ ((polRing K Z).mul H (prodP K Z Hs)) = L.zero := h
    rw [FactorRoot.EV_mul] at e
    cases hL _ _ e with
    | inl h1 => exact ⟨H, List.Mem.head Hs, h1⟩
    | inr h2 =>
      obtain ⟨H', hH', h3⟩ := root_of_prod K L φ Z θ h10 hL Hs h2
      exact ⟨H', List.Mem.tail H hH', h3⟩

end IrrProd

#print axioms IrrProd.prodP
#print axioms IrrProd.cofactor_gen
#print axioms IrrProd.nil_false
#print axioms IrrProd.one_of_monic0
#print axioms IrrProd.fac_all
#print axioms IrrProd.root_of_prod
