/-
  lang/IrrPow2 — irreducible polynomials of degree 2^(m+1) over 𝔽_ℓ exist (LGL P2d-0, T4, Tr23e-4: the degrees of
  the unramified tower). For a prime ℓ = j + 2 and every m,
      ∃ h̄ = (h0 :: hs) ++ [1] irreducible over ℤ/ℓ with |hs| + 1 = 2^(m+1).                     (irr_pow2)
  P = X^(ℓ^(2^(m+1))) − X is separable (lang/EmbSep) and splits into irreducible monics (lang/DvdAll.fac_allF).
  If no factor has degree 2^(m+1), every factor H has degree d | 2^(m+1) (lang/PeriodDvd), so d | 2^m
  (lang/Pow2Div) and H | Q = X^(ℓ^(2^m)) − X (lang/FrobDiv); then P | Q (DvdAll.prod_dvd), against
  deg P = (deg Q)^2 > deg Q (IrrProd.cofactor_gen). The factor of degree 2^(m+1) is found in the factor list.
    pow_add', pow2_pos, monic_unique, find_deg, cancel_l, irr_pow2
  Lean 4 core plus lang/DvdAll, lang/PeriodDvd, lang/Pow2Div, lang/EmbSep, lang/FinFac; proofs by hand (lib_ring,
  lib_nat), no axioms.
-/
import lang.DvdAll
import lang.PeriodDvd
import lang.Pow2Div
import lang.EmbSep
import lang.FinFac

namespace IrrPow2

open DetChain
open Found.Mot57 (coef Ext ext_symm)
open Found.Mot60 (ZTest PolT mk polRing mk_eq mk_val)
open ResEuclid (FieldT)
open MonicD (MonicD firstN)
open IrrProd (prodP)
open LibIrrDomain (Irr Dvd')

theorem pow_add' (a b : Nat) : ∀ c, a ^ (b + c) = a ^ b * a ^ c
  | 0 => by
    show a ^ b = a ^ b * 1
    lib_nat
  | c + 1 => by
    show a ^ (b + c) * a = a ^ b * (a ^ c * a)
    rw [pow_add' a b c]
    lib_nat

theorem pow2_pos : ∀ m : Nat, Exists fun k => 2 ^ m = k + 1
  | 0 => Exists.intro 0 rfl
  | m + 1 =>
    match pow2_pos m with
    | ⟨k, hk⟩ => Exists.intro (k + k + 1) (by
        show 2 ^ m * 2 = k + k + 1 + 1
        rw [hk]
        lib_nat)

theorem cancel_l : ∀ (a b c : Nat), a + b = a + c → b = c
  | 0, b, c, h => (by lib_nat : b = 0 + b).trans (h.trans (by lib_nat))
  | a + 1, b, c, h => cancel_l a b c (Nat.succ.inj ((by lib_nat : a + b + 1 = a + 1 + b).trans (h.trans (by lib_nat))))

section
variable {S : Type} (K : CRing S)

theorem monic_unique (h10 : K.one = K.zero → False) (p : List S) (a b : Nat) (ha : MonicD K p a) (hb : MonicD K p b) :
    a = b := by
  cases UnramGal.tri a b with
  | inl hlt => exact (h10 (hb.1.symm.trans (ha.2 b hlt))).elim
  | inr h2 =>
    cases h2 with
    | inl e => exact e
    | inr hgt => exact (h10 (ha.1.symm.trans (hb.2 a hgt))).elim

/-- a factor of degree D, or none. -/
theorem find_deg (Z : ZTest K) (h10 : K.one = K.zero → False) (D : Nat) : ∀ Hs : List (PolT K Z),
    (∀ H, H ∈ Hs → Exists fun e : Nat => MonicD K H.1 (e + 1) ∧ Irr (polRing K Z) H) →
    (Exists fun H => H ∈ Hs ∧ Exists fun e : Nat => MonicD K H.1 (e + 1) ∧ Irr (polRing K Z) H ∧ e + 1 = D) ∨
    (∀ H, H ∈ Hs → ∀ e : Nat, MonicD K H.1 (e + 1) → e + 1 = D → False)
  | [], _ => Or.inr (fun H h => (IrrProd.nil_false H h).elim)
  | H :: Hs, hH => by
    obtain ⟨e, hm, hi⟩ := hH H (List.Mem.head _)
    cases Nat.decEq (e + 1) D with
    | isTrue he => exact Or.inl ⟨H, List.Mem.head _, e, hm, hi, he⟩
    | isFalse hne =>
      cases find_deg Z h10 D Hs (fun H' h' => hH H' (List.Mem.tail _ h')) with
      | inl h =>
        obtain ⟨H', hH', rest⟩ := h
        exact Or.inl ⟨H', List.Mem.tail _ hH', rest⟩
      | inr h =>
        exact Or.inr (fun H' hH' e' hm' he' => by
          have hH'' : List.Mem H' (H :: Hs) := hH'
          cases hH'' with
          | head => exact hne ((monic_unique K h10 H.1 (e + 1) (e' + 1) hm hm').trans he')
          | tail _ h2 => exact h H' h2 e' hm' he')

end

/-- **an irreducible polynomial of degree 2^(m+1) over 𝔽_ℓ.** -/
theorem irr_pow2 (j : Nat) (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (m : Nat) :
    Exists fun h0 : ZMod.Zp (j + 1) => Exists fun hs : List (ZMod.Zp (j + 1)) =>
      Irr (polRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1))) (mk (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) ((h0 :: hs) ++ [(ZMod.ring (j + 1)).one]))
      ∧ hs.length + 1 = 2 ^ (m + 1) := by
  have h10 : (ZMod.ring (j + 1)).one = (ZMod.ring (j + 1)).zero → False := GaussDesc.red_pnz j
  obtain ⟨k, hk⟩ := pow2_pos m
  obtain ⟨n, hn⟩ := EmbFq.pow2 j (k + k + 1)
  obtain ⟨n', hn'⟩ := EmbFq.pow2 j k
  have hk2 : 2 ^ (m + 1) = k + k + 1 + 1 := by
    show 2 ^ m * 2 = k + k + 1 + 1
    rw [hk]
    lib_nat
  have hP : (j + 1 + 1) ^ (2 ^ (m + 1)) = n + 1 + 1 := by
    rw [hk2]
    exact hn
  have hQ : (j + 1 + 1) ^ (2 ^ m) = n' + 1 + 1 := by
    rw [hk]
    exact hn'
  have hsq : n + 1 + 1 = (n' + 1 + 1) * (n' + 1 + 1) := by
    rw [← hP, ← hQ]
    show (j + 1 + 1) ^ (2 ^ m * 2) = (j + 1 + 1) ^ (2 ^ m) * (j + 1 + 1) ^ (2 ^ m)
    rw [(by lib_nat : 2 ^ m * 2 = 2 ^ m + 2 ^ m), pow_add']
  have hsep : DerProd.Sep (ZMod.ring (j + 1)) (SplitXq.xq (ZMod.ring (j + 1)) n) :=
    EmbSep.sep_xq (ZMod.ring (j + 1)) n (by
      rw [← hn]
      exact EmbSep.nat1_pow j (k + k + 1))
  obtain ⟨Hs, hHs, hprod⟩ := DvdAll.fac_allF (ZMod.ring (j + 1)) (ZpField.zpField j hpr) h10 (FinFac.facOr_Zp j hpr)
    (n + 1 + 1) (SplitXq.xq (ZMod.ring (j + 1)) n) (n + 1 + 1) (Nat.le_refl _) (SplitXq.xq_monic (ZMod.ring (j + 1)) n) hsep
  have hrep : ∀ (H : PolT (ZMod.ring (j + 1)) (ZpField.zTest (j + 1))) (e : Nat), MonicD (ZMod.ring (j + 1)) H.1 (e + 1) →
      mk (ZMod.ring (j + 1)) (ZpField.zTest (j + 1))
        ((coef (ZMod.ring (j + 1)) H.1 0 :: firstN (ZMod.ring (j + 1)) H.1.tail e) ++ [(ZMod.ring (j + 1)).one]) = H :=
    fun H e hm => (mk_eq _ _ _ _ (ext_symm _ _ _ (MonicD.monic_split (ZMod.ring (j + 1)) (e + 1) H.1 hm))).trans (mk_val _ _ H)
  cases find_deg (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h10 (2 ^ (m + 1)) Hs hHs with
  | inl hf =>
    obtain ⟨H, _, e, hm, hirr, he⟩ := hf
    refine ⟨coef (ZMod.ring (j + 1)) H.1 0, firstN (ZMod.ring (j + 1)) H.1.tail e, ?_, ?_⟩
    · rw [hrep H e hm]
      exact hirr
    · rw [MonicD.len_firstN]
      exact he
  | inr hno =>
    exfalso
    have hdq : ∀ H, H ∈ Hs → Dvd' (polRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1))) H
        (mk (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (SplitXq.xq (ZMod.ring (j + 1)) n')) := fun H hH => by
      obtain ⟨e, hm, hirr⟩ := hHs H hH
      have e1 := hrep H e hm
      have hirr' : Irr (polRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)))
          (mk (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) ((coef (ZMod.ring (j + 1)) H.1 0 :: firstN (ZMod.ring (j + 1)) H.1.tail e) ++ [(ZMod.ring (j + 1)).one])) := by
        rw [e1]
        exact hirr
      obtain ⟨s, hs'⟩ := DvdAll.mem_dvd (ZMod.ring (j + 1)) (ZpField.zpField j hpr) Hs H hH
      have hPd : (polRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1))).add
          (mk (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (List.replicate ((j + 1 + 1) ^ (2 ^ (m + 1))) (ZMod.ring (j + 1)).zero ++ [(ZMod.ring (j + 1)).one]))
          ((polRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1))).neg (mk (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) [(ZMod.ring (j + 1)).zero, (ZMod.ring (j + 1)).one]))
          = (polRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1))).mul s
              (PolQuotZ.Gm (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (coef (ZMod.ring (j + 1)) H.1 0 :: firstN (ZMod.ring (j + 1)) H.1.tail e)) := by
        have hprod' : mk (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (SplitXq.xq (ZMod.ring (j + 1)) n)
            = prodP (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) Hs := hprod
        have hs'' : prodP (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) Hs = (polRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1))).mul H s := hs'
        rw [hP, EmbFq.xq_mk, hprod', hs'']
        exact ((polRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1))).mul_comm H s).trans
          (congrArg ((polRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1))).mul s) e1.symm)
      obtain ⟨q, hq⟩ := PeriodDvd.dvd_period j hpr (coef (ZMod.ring (j + 1)) H.1 0) (firstN (ZMod.ring (j + 1)) H.1.tail e)
        hirr' (2 ^ (m + 1)) s hPd
      cases Pow2Div.pow2_dvd m _ q hq.symm with
      | inl h1 =>
        rw [MonicD.len_firstN] at h1
        exact (hno H hH e hm h1).elim
      | inr h2 =>
        obtain ⟨q', hq'⟩ := h2
        obtain ⟨Q, hQd⟩ := FrobDiv.frob_div j hpr (coef (ZMod.ring (j + 1)) H.1 0) (firstN (ZMod.ring (j + 1)) H.1.tail e) hirr' q'
        rw [← hq', hQ, EmbFq.xq_mk] at hQd
        exact Exists.intro Q (hQd.trans (((polRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1))).mul_comm Q _).trans
          (congrArg (fun x => (polRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1))).mul x Q) e1)))
    obtain ⟨t, ht⟩ := DvdAll.prod_dvd (ZMod.ring (j + 1)) (ZpField.zpField j hpr) h10
      (mk (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (SplitXq.xq (ZMod.ring (j + 1)) n')) Hs (SplitXq.xq (ZMod.ring (j + 1)) n)
      hHs hdq hsep hprod
    rw [← hprod] at ht
    obtain ⟨_, k', _, hk', _⟩ := IrrProd.cofactor_gen (ZMod.ring (j + 1)) (ZpField.zpField j hpr) h10
      (SplitXq.xq (ZMod.ring (j + 1)) n') (SplitXq.xq (ZMod.ring (j + 1)) n) (n + 1) (SplitXq.xq_monic (ZMod.ring (j + 1)) n) t
      (n' + 1 + 1) (SplitXq.xq_monic (ZMod.ring (j + 1)) n') ht
    rw [hsq] at hk'
    have h0 : (n' + 1) * (n' + 1 + 1) + k' = 0 :=
      cancel_l (n' + 1 + 1) _ 0 ((by lib_nat : n' + 1 + 1 + ((n' + 1) * (n' + 1 + 1) + k') = k' + (n' + 1 + 1) * (n' + 1 + 1)).trans
        (hk'.trans (by lib_nat)))
    exact Nat.noConfusion ((by lib_nat : n' * n' + n' + n' + n' + k' + 1 + 1 = (n' + 1) * (n' + 1 + 1) + k').trans h0)

end IrrPow2

#print axioms IrrPow2.pow_add'
#print axioms IrrPow2.pow2_pos
#print axioms IrrPow2.cancel_l
#print axioms IrrPow2.monic_unique
#print axioms IrrPow2.find_deg
#print axioms IrrPow2.irr_pow2
