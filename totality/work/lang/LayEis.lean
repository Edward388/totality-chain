/-
  lang/LayEis — Eisenstein layers carry the layer hypotheses, so the Galois condition holds for them (LGL P2d-0,
  T4, K7c, MG9d-3c-3h). For G = (g0 :: gs) ++ [1] with G = x^(e′+1) + ℓ F, deg F < deg G and F(0) ≢ 0 (mod ℓ),
  the hypotheses LayH of lang/ConjBothU hold with φ = x (lang/EisIC.lin_irr, eis_test) (lay_eis); hence for every
  δ one precision n serves every Eisenstein layer G with a root sequence of h over it and H = G b + M_n e1:
  GalLev ℓ G (gal_lev_eis, through lang/GalLevN.gal_lev_n).
    lay_eis, gal_lev_eis
  Lean 4 core plus lang/GalLevN, lang/EisIC; proofs by hand, no axioms.
-/
import lang.GalLevN
import lang.EisIC

namespace LayEis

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

/-- **an Eisenstein layer satisfies the layer hypotheses.** -/
theorem lay_eis (j : Nat) (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (g0 : Int) (gs F : List Int)
    (e' : Nat) (hlen : F.length ≤ (g0 :: gs).length)
    (hG : Gm intR intZT (g0 :: gs) = (polRing intR intZT).add
      (pw (polRing intR intZT) (mk intR intZT ([0] ++ [intR.one])) (e' + 1))
      ((polRing intR intZT).mul (mk intR intZT [Int.ofNat (j + 1 + 1)]) (mk intR intZT F)))
    (h0 : IrrEx.redI j (coef intR F 0) = 0 → False) : ConjBothU.LayH j hpr g0 gs [0] F e' :=
  ⟨EisIC.lin_irr (ZMod.ring (j + 1)) (ZpField.zpField j hpr) (GaussDesc.red_pnz j) ((IntRed.rho (j + 1)).f 0),
    hG, EisIC.eis_test j g0 gs F hlen h0⟩

/-- **the Galois condition of every Eisenstein layer at one precision.** -/
theorem gal_lev_eis (j : Nat) (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1)
    (h : List Int) (hIq : ResField.Irr ratR ratFT (h.map castH.f))
    (C0 : Int) (Cs : List Int) (as : List (QT ratR ratFT.Z (h.map castH.f)))
    (has : ∀ i : Nat, ∀ hi : i < as.length, ev (qRing ratR ratFT.Z (h.map castH.f))
      (rv (((C0 :: Cs).map (iota intR intZT h).f).map (quotMapH intR intZT ratR ratFT.Z castH h).f)
        ++ [(qRing ratR ratFT.Z (h.map castH.f)).one]) (as.get ⟨i, hi⟩) = (qRing ratR ratFT.Z (h.map castH.f)).zero)
    (hne : ∀ i i2 : Nat, ∀ hi : i < as.length, ∀ hi2 : i2 < as.length, (i = i2 → False) →
      (QuotZT.qTestZ ratR ratFT.Z (h.map castH.f)).isZ ((qRing ratR ratFT.Z (h.map castH.f)).add (as.get ⟨i, hi⟩)
        ((qRing ratR ratFT.Z (h.map castH.f)).neg (as.get ⟨i2, hi2⟩))) = false) :
    ∀ δ : Nat, Exists fun n : Nat =>
    ∀ (g0 : Int) (gs F : List Int) (e' : Nat), F.length ≤ (g0 :: gs).length →
    Gm intR intZT (g0 :: gs) = (polRing intR intZT).add
      (pw (polRing intR intZT) (mk intR intZT ([0] ++ [intR.one])) (e' + 1))
      ((polRing intR intZT).mul (mk intR intZT [Int.ofNat (j + 1 + 1)]) (mk intR intZT F)) →
    (IrrEx.redI j (coef intR F 0) = 0 → False) →
    ∀ r0 : Nat → List Int, AlgClos.RootSeq (j + 2) (h ++ [intR.one]) ((g0 :: gs) ++ [intR.one]) r0 →
    ∀ (_ : 1 ≤ (g0 :: gs).length) (_ : ZTest (qRing intR intZT (g0 :: gs)))
      (f' : Nat) (_ : MonicD intR ([0] ++ [intR.one]) (f' + 1)) (_ : (e' + 1) * (f' + 1) ≤ (g0 :: gs).length)
      (FL U V W : QT intR intZT (g0 :: gs))
      (_ : (qRing intR intZT (g0 :: gs)).add (pw (qRing intR intZT (g0 :: gs)) (qred intR intZT (g0 :: gs) (mk intR intZT ([0] ++ [intR.one]))) (e' + 1))
        ((qRing intR intZT (g0 :: gs)).mul ((iota intR intZT (g0 :: gs)).f (Int.ofNat (j + 1 + 1))) FL) = (qRing intR intZT (g0 :: gs)).zero)
      (_ : (qRing intR intZT (g0 :: gs)).add ((qRing intR intZT (g0 :: gs)).mul FL U) ((qRing intR intZT (g0 :: gs)).mul (qred intR intZT (g0 :: gs) (mk intR intZT ([0] ++ [intR.one]))) V)
        = (qRing intR intZT (g0 :: gs)).add (qRing intR intZT (g0 :: gs)).one ((qRing intR intZT (g0 :: gs)).mul ((iota intR intZT (g0 :: gs)).f (Int.ofNat (j + 1 + 1))) W))
      (dq : Nat) (_ : gs.length + 1 + dq = as.length)
      (_ : ∀ d, d ∣ (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (wd : Nat) (_ : FTAChain.Dv (j + 1 + 1) wd → False)
      (A B E : List Int) (_ : HB j δ wd (rv (C0 :: Cs) ++ [intR.one]) A B E) (_ : MonicD intR (rv (C0 :: Cs) ++ [intR.one]) (dq + (gs.length + 1))),
      ∀ (b e1 : PolT intR intZT),
      mk intR intZT (rv (C0 :: Cs) ++ [intR.one]) = (polRing intR intZT).add ((polRing intR intZT).mul (mk intR intZT ((g0 :: gs) ++ [intR.one])) b)
        ((polRing intR intZT).mul (mk intR intZT [Mn j δ n]) e1) →
      GalLev.GalLev (j + 1 + 1) ((g0 :: gs) ++ [intR.one]) := by
  intro δ
  obtain ⟨n, hn⟩ := GalLevN.gal_lev_n j hpr h hIq C0 Cs as has hne δ
  exact ⟨n, fun g0 gs F e' hlen hG0 h0 r0 hr0 hw Zq f' hφ' hdeg FL U V W hG hB dq hab hp wd hnd A B E hBH hm b e1 hH =>
    hn g0 gs [0] F e' (lay_eis j hpr g0 gs F e' hlen hG0 h0) r0 hr0 hw Zq f' hφ' hdeg FL U V W hG hB dq hab hp wd hnd A B E hBH hm b e1 hH⟩

end LayEis

#print axioms LayEis.lay_eis
#print axioms LayEis.gal_lev_eis
