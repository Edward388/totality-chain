/-
  lang/ConjGlobal — roots in the number field give root sequences in a Dedekind layer (LGL P2d-0, T4, Tr23f-3g,
  K7c, MG9c-9b). Let ℓ = j + 2 be prime, the layer R = ℤ[y]/(G), G = (g0 :: gs) ++ [1], pass Dedekind's criterion,
  and r be a root sequence in R of the global H = h ++ [1]. If a ∈ ℚ[θ] = ℚ[x]/(h) is a root of the monic integer
  polynomial rv(C0 :: Cs) ++ [1] (for instance a conjugate of θ, with C0 :: Cs from H), then
      ∃ r′, AlgClos.RootSeq ℓ (rv (C0 :: Cs) ++ [1]) G r′                                         (conj_global)
  The numerator relation over k + 1 (lang/ConjNum.conj_rel), the split k + 1 = ℓ^v w with ℓ ∤ w
  (lang/ValSplit.val_split) and lang/LayerConj.conj_root_layer.
    conj_global
  Lean 4 core plus lang/ConjNum, lang/LayerConj; proofs by hand, no axioms.
-/
import lang.ConjNum
import lang.LayerConj

namespace ConjGlobal

open DetChain LibRing HomVal
open LibInt (intR)
open LibRat (Q ratR)
open LibPoly (ev)
open Found.Mot60 (ZTest PolT mk polRing)
open PolQuotZ (QT qRing qred Gm)
open AdjRootZ (iota)
open QuotMap (quotMapH)
open KronDivZ (castH)
open RatFieldT (ratFT)
open LocDich (intZT)
open HqEv (rv)

/-- **every root in the number field of a monic integer polynomial has a root sequence in a Dedekind layer.** -/
theorem conj_global (j : Nat) (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1)
    (g0 : Int) (gs p F : List Int) (e' : Nat)
    (hI : ResField.Irr (ZMod.ring (j + 1)) (ZpField.zpField j hpr) (p.map (IntRed.rho (j + 1)).f))
    (hG : Gm intR intZT (g0 :: gs) = (polRing intR intZT).add
      (pw (polRing intR intZT) (mk intR intZT (p ++ [intR.one])) (e' + 1))
      ((polRing intR intZT).mul (mk intR intZT [Int.ofNat (j + 1 + 1)]) (mk intR intZT F)))
    (hF : LayerM.inM j (g0 :: gs) p (qred intR intZT (g0 :: gs) (mk intR intZT F)) = false)
    (h : List Int) (r : Nat → List Int) (hr : AlgClos.RootSeq (j + 2) (h ++ [intR.one]) ((g0 :: gs) ++ [intR.one]) r)
    (C0 : Int) (Cs : List Int) (a : QT ratR ratFT.Z (h.map castH.f))
    (ha : ev (qRing ratR ratFT.Z (h.map castH.f))
      (rv (((C0 :: Cs).map (iota intR intZT h).f).map (quotMapH intR intZT ratR ratFT.Z castH h).f)
        ++ [(qRing ratR ratFT.Z (h.map castH.f)).one]) a = (qRing ratR ratFT.Z (h.map castH.f)).zero) :
    Exists fun r' : Nat → List Int => AlgClos.RootSeq (j + 2) (rv (C0 :: Cs) ++ [intR.one]) ((g0 :: gs) ++ [intR.one]) r' := by
  obtain ⟨k, P, s, hs⟩ := ConjNum.conj_rel h C0 Cs a ha
  obtain ⟨v, w, hvw, hw⟩ := ValSplit.val_split j (k + 1) (Nat.succ_pos k)
  have e1 : (iota intR intZT (g0 :: gs)).f (Int.ofNat (k + 1))
      = (iota intR intZT (g0 :: gs)).f (intR.mul (Int.ofNat ((j + 1 + 1) ^ v)) (Int.ofNat w)) := by
    rw [hvw]
    all_goals rfl
  have hD : (iota intR intZT (g0 :: gs)).f (Int.ofNat (k + 1)) = (qRing intR intZT (g0 :: gs)).mul
      ((iota intR intZT (g0 :: gs)).f (Int.ofNat w))
      (pw (qRing intR intZT (g0 :: gs)) ((iota intR intZT (g0 :: gs)).f (Int.ofNat (j + 2))) v) := by
    rw [e1, (iota intR intZT (g0 :: gs)).mul, RootSeqLayer.iota_pow (g0 :: gs) (j + 1 + 1) v]
    exact (qRing intR intZT (g0 :: gs)).mul_comm _ _
  exact LayerConj.conj_root_layer j hpr g0 gs p F e' hI hG hF h r hr v w hw (Int.ofNat (k + 1)) C0 Cs P s hs hD

end ConjGlobal

#print axioms ConjGlobal.conj_global
