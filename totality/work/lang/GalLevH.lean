/-
  lang/GalLevH — the Galois condition at one level when the split polynomial is the defining polynomial of the
  number field (LGL P2d-0, T4, K7c, MG9d-3c-3h). If H = C0 :: Cs ++ [1] (reversed) is h ++ [1] itself, i.e. the
  number field ℚ[y]/(h) contains all roots of h (a Galois field), then the root sequence of h over the layer G that
  lang/GalLevN.gal_lev_n asks for comes from the factorization H = G b + M_n e1 and the Bézout identity of H
  (lang/RootSeqLayer.root_seq_layer, Newton's method started at the generator of the layer). So for every δ one
  precision n gives GalLev ℓ G for every Dedekind layer G with H = G b + M_n e1 (gal_lev_h).
    gal_lev_h
  Lean 4 core plus lang/GalLevN, lang/RootSeqLayer; proofs by hand, no axioms.
-/
import lang.GalLevN
import lang.RootSeqLayer

namespace GalLevH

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

/-- **the Galois condition of every Dedekind layer of a Galois number field at one precision.** -/
theorem gal_lev_h (j : Nat) (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1)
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
    ∀ (g0 : Int) (gs p F : List Int) (e' : Nat), ConjBothU.LayH j hpr g0 gs p F e' →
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
  obtain ⟨n, hn⟩ := GalLevN.gal_lev_n j hpr h hIq C0 Cs as has hne δ
  refine ⟨n, fun g0 gs p F e' hL hw Zq f' hφ' hdeg FL U V W hG hB dq hab hp wd hnd A B E hBH hm b e1 hH => ?_⟩
  have hH' := hH
  rw [hHh] at hH'
  have hBH' := hBH
  rw [hHh] at hBH'
  obtain ⟨r0, hr0⟩ := RootSeqLayer.root_seq_layer j hp δ wd hnd (g0 :: gs) (h ++ [intR.one]) A B E b e1 n hH' hBH'
  exact hn g0 gs p F e' hL r0 hr0 hw Zq f' hφ' hdeg FL U V W hG hB dq hab hp wd hnd A B E hBH hm b e1 hH

end GalLevH

#print axioms GalLevH.gal_lev_h
