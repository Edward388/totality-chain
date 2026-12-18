/-
  lang/GalLevCoef — the Galois condition at a tower level for a layer that is only congruent modulo ℓ² to a layer
  satisfying Dedekind's hypotheses (LGL P2d-0, T4, K7c, MG9d-3c-3h, Serre generator step). In lang/GalLevH the layer
  g0 :: gs must satisfy ConjBothU.LayH. Here it suffices that g0 :: gs ≡ h0 :: hs coefficientwise modulo ℓ², with the
  same length, where h0 :: hs satisfies LayH with a short F0 (the minimal polynomial of a local generator β, approximated
  by the local factor of a global θ): lang/DedCoef transports LayH (gal_lev_coef).
    gal_lev_coef
  Lean 4 core plus lang/GalLevH, lang/DedCoef; proofs by hand, no axioms.
-/
import lang.GalLevH
import lang.DedCoef

namespace GalLevCoef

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

/-- **the Galois condition for a layer congruent mod ℓ² to a Dedekind layer.** -/
theorem gal_lev_coef (j : Nat) (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1)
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
    ∀ (g0 : Int) (gs p : List Int) (e' : Nat) (h0 : Int) (hs F0 D : List Int),
    ConjBothU.LayH j hpr h0 hs p F0 e' → F0.length ≤ (h0 :: hs).length →
    gs.length = hs.length → D.length ≤ (h0 :: hs).length →
    (∀ i, coef intR (g0 :: gs) i
      = coef intR (h0 :: hs) i + Int.ofNat (j + 1 + 1) * (Int.ofNat (j + 1 + 1) * coef intR D i)) →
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
  exact ⟨n, fun g0 gs p e' h0 hs F0 D hL hF0 hl hD hc hw Zq f' hφ' hdeg FL U V W hG hB dq hab hp wd hnd A B E hBH hm b e1 hH =>
    hn g0 gs p _ e' (DedCoef.ded_coef j hpr h0 hs p F0 e' hL hF0 g0 gs D hl hD hc) hw Zq f' hφ' hdeg FL U V W hG hB dq hab
      hp wd hnd A B E hBH hm b e1 hH⟩

end GalLevCoef

#print axioms GalLevCoef.gal_lev_coef
