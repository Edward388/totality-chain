/-
  lang/WGalG — the layer polynomial has all its roots in its own layer (LGL P2d-0, T4, K7c, MG9d-3c-3h: the
  condition Tower.galois for a level). Take for w the local factor G = g0 :: gs ++ [1] that defines the Dedekind
  layer itself (H = G b + M_n e′, lang/LocFirst): lang/WConjD.w_conj_d gives deg G = |gs| + 1 root sequences of G
  over the layer of G, pairwise distinct, and lang/GalList.gal_form puts them in the form of Tower.galois
  (membership, indices) (w_gal).
    w_gal
  Lean 4 core plus lang/WConjD, lang/GalList; proofs by hand, no axioms.
-/
import lang.WConjD
import lang.GalList

namespace WGalG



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

/-- **the layer polynomial G has deg G pairwise distinct root sequences over its own layer.** -/
theorem w_gal (j : Nat) (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (g0 : Int) (gs p F : List Int)
    (e' : Nat)
    (hI : ResField.Irr (ZMod.ring (j + 1)) (ZpField.zpField j hpr) (p.map (IntRed.rho (j + 1)).f))
    (hGm : Gm intR intZT (g0 :: gs) = (polRing intR intZT).add
      (pw (polRing intR intZT) (mk intR intZT (p ++ [intR.one])) (e' + 1))
      ((polRing intR intZT).mul (mk intR intZT [Int.ofNat (j + 1 + 1)]) (mk intR intZT F)))
    (hF : LayerM.inM j (g0 :: gs) p (qred intR intZT (g0 :: gs) (mk intR intZT F)) = false)
    (h : List Int) (hIq : ResField.Irr ratR ratFT (h.map castH.f))
    (r0 : Nat → List Int) (hr0 : AlgClos.RootSeq (j + 2) (h ++ [intR.one]) ((g0 :: gs) ++ [intR.one]) r0)
    (C0 : Int) (Cs : List Int) (as : List (QT ratR ratFT.Z (h.map castH.f)))
    (has : ∀ i : Nat, ∀ hi : i < as.length, ev (qRing ratR ratFT.Z (h.map castH.f))
      (rv (((C0 :: Cs).map (iota intR intZT h).f).map (quotMapH intR intZT ratR ratFT.Z castH h).f)
        ++ [(qRing ratR ratFT.Z (h.map castH.f)).one]) (as.get ⟨i, hi⟩) = (qRing ratR ratFT.Z (h.map castH.f)).zero)
    (hne : ∀ i i2 : Nat, ∀ hi : i < as.length, ∀ hi2 : i2 < as.length, (i = i2 → False) →
      (QuotZT.qTestZ ratR ratFT.Z (h.map castH.f)).isZ ((qRing ratR ratFT.Z (h.map castH.f)).add (as.get ⟨i, hi⟩)
        ((qRing ratR ratFT.Z (h.map castH.f)).neg (as.get ⟨i2, hi2⟩))) = false)
    (hw : 1 ≤ (g0 :: gs).length) (Zq : ZTest (qRing intR intZT (g0 :: gs)))
    (f' : Nat) (hφ' : MonicD intR (p ++ [intR.one]) (f' + 1)) (hdeg : (e' + 1) * (f' + 1) ≤ (g0 :: gs).length)
    (FL U V W : QT intR intZT (g0 :: gs))
    (hG : (qRing intR intZT (g0 :: gs)).add (pw (qRing intR intZT (g0 :: gs)) (qred intR intZT (g0 :: gs) (mk intR intZT (p ++ [intR.one]))) (e' + 1))
      ((qRing intR intZT (g0 :: gs)).mul ((iota intR intZT (g0 :: gs)).f (Int.ofNat (j + 1 + 1))) FL) = (qRing intR intZT (g0 :: gs)).zero)
    (hB : (qRing intR intZT (g0 :: gs)).add ((qRing intR intZT (g0 :: gs)).mul FL U) ((qRing intR intZT (g0 :: gs)).mul (qred intR intZT (g0 :: gs) (mk intR intZT (p ++ [intR.one]))) V)
      = (qRing intR intZT (g0 :: gs)).add (qRing intR intZT (g0 :: gs)).one ((qRing intR intZT (g0 :: gs)).mul ((iota intR intZT (g0 :: gs)).f (Int.ofNat (j + 1 + 1))) W))
    (dq δ : Nat) (hab : gs.length + 1 + dq = as.length)
    (hp : ∀ d, d ∣ (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (wd : Nat) (hnd : FTAChain.Dv (j + 1 + 1) wd → False)
    (A B E : List Int) (hBH : HB j δ wd (rv (C0 :: Cs) ++ [intR.one]) A B E) (hm : MonicD intR (rv (C0 :: Cs) ++ [intR.one]) (dq + (gs.length + 1))) :
    Exists fun cs : List (CD h) => cs.length = as.length ∧ Exists fun cG : Nat => Exists fun cB : Nat =>
      ∀ n c : Nat, δ + δ + 1 + n = cG + 0 + 1 + (cB + 0 + 1) + c →
      ∀ (b e1 : PolT intR intZT),
      mk intR intZT (rv (C0 :: Cs) ++ [intR.one]) = (polRing intR intZT).add ((polRing intR intZT).mul (mk intR intZT ((g0 :: gs) ++ [intR.one])) b)
        ((polRing intR intZT).mul (mk intR intZT [Mn j δ n]) e1) →
      Exists fun rs : List (Nat → List Int) => rs.length = gs.length + 1 ∧
        (∀ r', r' ∈ rs → AlgClos.RootSeq (j + 1 + 1) ((g0 :: gs) ++ [intR.one]) ((g0 :: gs) ++ [intR.one]) r') ∧
        ∀ a b : Nat, ∀ ha : a < rs.length, ∀ hb : b < rs.length, a ≠ b →
          AlgClos.DistinctSeq (j + 1 + 1) ((g0 :: gs) ++ [intR.one]) (rs.get ⟨a, ha⟩) (rs.get ⟨b, hb⟩) := by
  obtain ⟨cs, hl, cG, cB, hW⟩ := WConjD.w_conj_d j hpr g0 gs p F e' hI hGm hF h hIq r0 hr0 C0 Cs as has hne hw Zq f' hφ'
    hdeg FL U V W hG hB gs.length dq δ hab hp wd hnd A B E hBH hm
  exact ⟨cs, hl, cG, cB, fun n c hK b e1 hH =>
    GalList.gal_form (j + 1 + 1) ((g0 :: gs) ++ [intR.one]) _ (gs.length + 1) (hW n c hK (g0 :: gs) b e1 rfl hH)⟩

end WGalG

#print axioms WGalG.w_gal
