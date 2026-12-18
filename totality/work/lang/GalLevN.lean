/-
  lang/GalLevN — the Galois condition at one level with the precision fixed before the layer (LGL P2d-0, T4,
  K7c, MG9d-3c-3h, toward Tower.galois). For every δ there is one precision n, depending only on h, the
  polynomial H = C0 :: Cs ++ [1] and its roots (lang/WGalN.w_gal_n), such that every Dedekind layer
  G = g0 :: gs ++ [1] (LayH) with a root sequence of h over it and a factorization H = G b + M_n e1 satisfies
  GalLev ℓ G (lang/GalLev.gal_lev_of): G has deg G pairwise distinct root sequences over its own layer
  (gal_lev_n).
    gal_lev_n
  Lean 4 core plus lang/WGalN, lang/GalLev; proofs by hand, no axioms.
-/
import lang.WGalN
import lang.GalLev

namespace GalLevN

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

/-- **one precision n for the Galois condition of every layer.** -/
theorem gal_lev_n (j : Nat) (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1)
    (h : List Int) (hIq : ResField.Irr ratR ratFT (h.map castH.f))
    (C0 : Int) (Cs : List Int) (as : List (QT ratR ratFT.Z (h.map castH.f)))
    (has : ∀ i : Nat, ∀ hi : i < as.length, ev (qRing ratR ratFT.Z (h.map castH.f))
      (rv (((C0 :: Cs).map (iota intR intZT h).f).map (quotMapH intR intZT ratR ratFT.Z castH h).f)
        ++ [(qRing ratR ratFT.Z (h.map castH.f)).one]) (as.get ⟨i, hi⟩) = (qRing ratR ratFT.Z (h.map castH.f)).zero)
    (hne : ∀ i i2 : Nat, ∀ hi : i < as.length, ∀ hi2 : i2 < as.length, (i = i2 → False) →
      (QuotZT.qTestZ ratR ratFT.Z (h.map castH.f)).isZ ((qRing ratR ratFT.Z (h.map castH.f)).add (as.get ⟨i, hi⟩)
        ((qRing ratR ratFT.Z (h.map castH.f)).neg (as.get ⟨i2, hi2⟩))) = false) :
    ∀ δ : Nat, Exists fun n : Nat =>
    ∀ (g0 : Int) (gs p F : List Int) (e' : Nat), ConjBothU.LayH j hpr g0 gs p F e' →
    ∀ r0 : Nat → List Int, AlgClos.RootSeq (j + 2) (h ++ [intR.one]) ((g0 :: gs) ++ [intR.one]) r0 →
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
  obtain ⟨_, _, hW⟩ := WGalN.w_gal_n j hpr h hIq C0 Cs as has hne
  intro δ
  obtain ⟨n, hn⟩ := hW δ
  exact ⟨n, fun g0 gs p F e' hL r0 hr0 hw Zq f' hφ' hdeg FL U V W hG hB dq hab hp wd hnd A B E hBH hm b e1 hH =>
    GalLev.gal_lev_of (j + 1 + 1) g0 gs (hn g0 gs p F e' hL r0 hr0 hw Zq f' hφ' hdeg FL U V W hG hB dq hab hp wd hnd A B E hBH hm b e1 hH)⟩

end GalLevN

#print axioms GalLevN.gal_lev_n
