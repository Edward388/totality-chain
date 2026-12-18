/-
  lang/LayDed — layers certified by Dedekind's test carry the layer hypotheses (LGL P2d-0, T4, K7c, MG9d-3c-3h).
  If φ̄ = (p ++ [1]) mod ℓ is irreducible and the Boolean test lang/DedTest.dedT j g0 gs p e′ F succeeds
  (G = φ^(e′+1) + ℓ F as lists and the remainder test fails for F), then ConjBothU.LayH holds (lay_ded: ded_G,
  ded_F). So for a Galois number field (H = h ++ [1]) one precision n gives GalLev ℓ G for every layer G that passes
  the test and divides H at precision M_n (gal_lev_ded, through lang/GalLevH.gal_lev_h): the Galois condition of a
  level reduces to one computation.
    lay_ded, gal_lev_ded
  Lean 4 core plus lang/GalLevH, lang/DedTest; proofs by hand, no axioms.
-/
import lang.GalLevH
import lang.DedTest

namespace LayDed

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

/-- **a layer passing Dedekind's test satisfies the layer hypotheses.** -/
theorem lay_ded (j : Nat) (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (g0 : Int) (gs p F : List Int)
    (e' : Nat) (hI : ResField.Irr (ZMod.ring (j + 1)) (ZpField.zpField j hpr) (p.map (IntRed.rho (j + 1)).f))
    (h : DedTest.dedT j g0 gs p e' F = true) : ConjBothU.LayH j hpr g0 gs p F e' :=
  ⟨hI, DedTest.ded_G j g0 gs p e' F h, DedTest.ded_F j g0 gs p e' F h⟩

/-- **the Galois condition of every layer passing Dedekind's test at one precision.** -/
theorem gal_lev_ded (j : Nat) (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1)
    (h : List Int) (hIq : ResField.Irr ratR ratFT (h.map castH.f))
    (C0 : Int) (Cs : List Int) (as : List (QT ratR ratFT.Z (h.map castH.f)))
    (has : ∀ i : Nat, ∀ hi : i < as.length, ev (qRing ratR ratFT.Z (h.map castH.f))
      (rv (((C0 :: Cs).map (iota intR intZT h).f).map (quotMapH intR intZT ratR ratFT.Z castH h).f)
        ++ [(qRing ratR ratFT.Z (h.map castH.f)).one]) (as.get ⟨i, hi⟩) = (qRing ratR ratFT.Z (h.map castH.f)).zero)
    (hne : ∀ i i2 : Nat, ∀ hi : i < as.length, ∀ hi2 : i2 < as.length, (i = i2 → False) →
      (QuotZT.qTestZ ratR ratFT.Z (h.map castH.f)).isZ ((qRing ratR ratFT.Z (h.map castH.f)).add (as.get ⟨i, hi⟩)
        ((qRing ratR ratFT.Z (h.map castH.f)).neg (as.get ⟨i2, hi2⟩))) = false)
    (hHh : rv (C0 :: Cs) = h) :
    ∀ δ : Nat, Exists fun n : Nat =>
    ∀ (g0 : Int) (gs p F : List Int) (e' : Nat),
    ResField.Irr (ZMod.ring (j + 1)) (ZpField.zpField j hpr) (p.map (IntRed.rho (j + 1)).f) →
    DedTest.dedT j g0 gs p e' F = true →
    ∀ (_ : 1 ≤ (g0 :: gs).length) (_ : ZTest (qRing intR intZT (g0 :: gs)))
      (f' : Nat) (_ : MonicD intR (p ++ [intR.one]) (f' + 1)) (_ : (e' + 1) * (f' + 1) ≤ (g0 :: gs).length)
      (FL U V W : QT intR intZT (g0 :: gs))
      (_ : (qRing intR intZT (g0 :: gs)).add (pw (qRing intR intZT (g0 :: gs)) (qred intR intZT (g0 :: gs) (mk intR intZT (p ++ [intR.one]))) (e' + 1))
        ((qRing intR intZT (g0 :: gs)).mul ((iota intR intZT (g0 :: gs)).f (Int.ofNat (j + 1 + 1))) FL) = (qRing intR intZT (g0 :: gs)).zero)
      (_ : (qRing intR intZT (g0 :: gs)).add ((qRing intR intZT (g0 :: gs)).mul FL U) ((qRing intR intZT (g0 :: gs)).mul (qred intR intZT (g0 :: gs) (mk intR intZT (p ++ [intR.one]))) V)
        = (qRing intR intZT (g0 :: gs)).add (qRing intR intZT (g0 :: gs)).one ((qRing intR intZT (g0 :: gs)).mul ((iota intR intZT (g0 :: gs)).f (Int.ofNat (j + 1 + 1))) W))
      (dq : Nat) (_ : gs.length + 1 + dq = as.length)
      (_ : ∀ d, d ∣ (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (wd : Nat) (_ : FTAChain.Dv (j + 1 + 1) wd → False)
      (A B E : List Int) (_ : HB j δ wd (rv (C0 :: Cs) ++ [intR.one]) A B E) (_ : MonicD intR (rv (C0 :: Cs) ++ [intR.one]) (dq + (gs.length + 1))),
      ∀ (b e1 : PolT intR intZT),
      mk intR intZT (rv (C0 :: Cs) ++ [intR.one]) = (polRing intR intZT).add ((polRing intR intZT).mul (mk intR intZT ((g0 :: gs) ++ [intR.one])) b)
        ((polRing intR intZT).mul (mk intR intZT [Mn j δ n]) e1) →
      GalLev.GalLev (j + 1 + 1) ((g0 :: gs) ++ [intR.one]) := by
  intro δ
  obtain ⟨n, hn⟩ := GalLevH.gal_lev_h j hpr h hIq C0 Cs as has hne hHh δ
  exact ⟨n, fun g0 gs p F e' hI hD hw Zq f' hφ' hdeg FL U V W hG hB dq hab hp wd hnd A B E hBH hm b e1 hH =>
    hn g0 gs p F e' (lay_ded j hpr g0 gs p F e' hI hD) hw Zq f' hφ' hdeg FL U V W hG hB dq hab hp wd hnd A B E hBH hm b e1 hH⟩

end LayDed

#print axioms LayDed.lay_ded
#print axioms LayDed.gal_lev_ded
