/-
  lang/WGalU — lang/WGalE.w_gal_e with the pair constant D chosen before the layer (LGL P2d-0, T4, K7c,
  MG9d-3c-3h): one D, depending only on h, C0 :: Cs and its roots as (lang/WConjU.w_conj_u), such that for every
  Dedekind layer G = g0 :: gs ++ [1] and every precision n with δ + δ + 1 + n ≥ cG + cB + 2, where
  cG + 1 = (D′+1)^tri(deg G + 1), cB + 1 = (D′+1)^tri(dq + 1), D′ = D (2δ+1) + 2δ, a factorization
  H = G b + M_n e1 gives deg G pairwise distinct root sequences of G over its own layer (w_gal_u).
    w_gal_u
  Lean 4 core plus lang/WConjU, lang/GalList; proofs by hand, no axioms.
-/
import lang.WConjU
import lang.GalList

namespace WGalU



open DetChain LibRing HomVal
open LibInt (intR)
open LibRat (Q ratR)
open LibPoly (ev)
open Found.Mot57 (coef)
open Found.Mot60 (ZTest PolT mk polRing)
open PolQuotZ (QT qRing qred Gm)
open AdjRootZ (iota)
open QuotMap (psi quotMapH)
open KronDivZ (castH)
open RatFieldT (ratFT)
open LocDich (intZT)
open HqEv (rv)
open ConjList (CD)
open FiltCount (filt)
open MonicD (MonicD)
open RootDichM (pm2)
open RootFix (pT)
open LocFirst (Mn HB)
open WPickC (GwL)
open HSplitD (tri)

/-- **the layer polynomial G with the pair constant D chosen before the layer.** -/
theorem w_gal_u (j : Nat) (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1)
    (h : List Int) (hIq : ResField.Irr ratR ratFT (h.map castH.f))
    (C0 : Int) (Cs : List Int) (as : List (QT ratR ratFT.Z (h.map castH.f)))
    (has : ∀ i : Nat, ∀ hi : i < as.length, ev (qRing ratR ratFT.Z (h.map castH.f))
      (rv (((C0 :: Cs).map (iota intR intZT h).f).map (quotMapH intR intZT ratR ratFT.Z castH h).f)
        ++ [(qRing ratR ratFT.Z (h.map castH.f)).one]) (as.get ⟨i, hi⟩) = (qRing ratR ratFT.Z (h.map castH.f)).zero)
    (hne : ∀ i i2 : Nat, ∀ hi : i < as.length, ∀ hi2 : i2 < as.length, (i = i2 → False) →
      (QuotZT.qTestZ ratR ratFT.Z (h.map castH.f)).isZ ((qRing ratR ratFT.Z (h.map castH.f)).add (as.get ⟨i, hi⟩)
        ((qRing ratR ratFT.Z (h.map castH.f)).neg (as.get ⟨i2, hi2⟩))) = false) :
    Exists fun cs : List (CD h) => cs.length = as.length ∧ Exists fun D : Nat =>
    ∀ (g0 : Int) (gs p F : List Int) (e' : Nat), ConjBothU.LayH j hpr g0 gs p F e' →
    ∀ r0 : Nat → List Int, AlgClos.RootSeq (j + 2) (h ++ [intR.one]) ((g0 :: gs) ++ [intR.one]) r0 →
    ∀ (_ : 1 ≤ (g0 :: gs).length) (_ : ZTest (qRing intR intZT (g0 :: gs)))
      (f' : Nat) (_ : MonicD intR (p ++ [intR.one]) (f' + 1)) (_ : (e' + 1) * (f' + 1) ≤ (g0 :: gs).length)
      (FL U V W : QT intR intZT (g0 :: gs))
      (_ : (qRing intR intZT (g0 :: gs)).add (pw (qRing intR intZT (g0 :: gs)) (qred intR intZT (g0 :: gs) (mk intR intZT (p ++ [intR.one]))) (e' + 1))
        ((qRing intR intZT (g0 :: gs)).mul ((iota intR intZT (g0 :: gs)).f (Int.ofNat (j + 1 + 1))) FL) = (qRing intR intZT (g0 :: gs)).zero)
      (_ : (qRing intR intZT (g0 :: gs)).add ((qRing intR intZT (g0 :: gs)).mul FL U) ((qRing intR intZT (g0 :: gs)).mul (qred intR intZT (g0 :: gs) (mk intR intZT (p ++ [intR.one]))) V)
        = (qRing intR intZT (g0 :: gs)).add (qRing intR intZT (g0 :: gs)).one ((qRing intR intZT (g0 :: gs)).mul ((iota intR intZT (g0 :: gs)).f (Int.ofNat (j + 1 + 1))) W))
      (dq δ : Nat) (_ : gs.length + 1 + dq = as.length)
      (_ : ∀ d, d ∣ (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (wd : Nat) (_ : FTAChain.Dv (j + 1 + 1) wd → False)
      (A B E : List Int) (_ : HB j δ wd (rv (C0 :: Cs) ++ [intR.one]) A B E) (_ : MonicD intR (rv (C0 :: Cs) ++ [intR.one]) (dq + (gs.length + 1))),
    Exists fun cG : Nat => Exists fun cB : Nat =>
      (D * (δ + δ + 1) + (δ + δ) + 1) ^ tri (gs.length + 1 + 1) = cG + 1 ∧ (D * (δ + δ + 1) + (δ + δ) + 1) ^ tri (dq + 1) = cB + 1 ∧
      ∀ n c : Nat, δ + δ + 1 + n = cG + 0 + 1 + (cB + 0 + 1) + c →
      ∀ (b e1 : PolT intR intZT),
      mk intR intZT (rv (C0 :: Cs) ++ [intR.one]) = (polRing intR intZT).add ((polRing intR intZT).mul (mk intR intZT ((g0 :: gs) ++ [intR.one])) b)
        ((polRing intR intZT).mul (mk intR intZT [Mn j δ n]) e1) →
      Exists fun rs : List (Nat → List Int) => rs.length = gs.length + 1 ∧
        (∀ r', r' ∈ rs → AlgClos.RootSeq (j + 1 + 1) ((g0 :: gs) ++ [intR.one]) ((g0 :: gs) ++ [intR.one]) r') ∧
        ∀ a b : Nat, ∀ ha : a < rs.length, ∀ hb : b < rs.length, a ≠ b →
          AlgClos.DistinctSeq (j + 1 + 1) ((g0 :: gs) ++ [intR.one]) (rs.get ⟨a, ha⟩) (rs.get ⟨b, hb⟩) := by
  obtain ⟨cs, hl, D, hW⟩ := WConjU.w_conj_u j hpr h hIq C0 Cs as has hne
  refine ⟨cs, hl, D, fun g0 gs p F e' hL r0 hr0 hw Zq f' hφ' hdeg FL U V W hG hB dq δ hab hp wd hnd A B E hBH hm => ?_⟩
  obtain ⟨cG, cB, hcG, hcB, hW2⟩ := hW g0 gs p F e' hL r0 hr0 hw Zq f' hφ' hdeg FL U V W hG hB gs.length dq δ hab hp wd hnd A B E hBH hm
  exact ⟨cG, cB, hcG, hcB, fun n c hK b e1 hH =>
    GalList.gal_form (j + 1 + 1) ((g0 :: gs) ++ [intR.one]) _ (gs.length + 1) (hW2 n c hK (g0 :: gs) b e1 rfl hH)⟩

end WGalU

#print axioms WGalU.w_gal_u
