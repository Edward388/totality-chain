/-
  lang/LayerConj — the conjugates of a global root lie in a Dedekind layer, as root sequences (LGL P2d-0, T4,
  Tr23f-3g, K7c, MG9c-8e). Let ℓ = j + 2 be prime and the layer R = ℤ[y]/(G), G = (g0 :: gs) ++ [1], satisfy
  Dedekind's criterion (G = φ^(e′+1) + ℓF with the test LayerM.inM failing, φ̄ irreducible). If r is a root
  sequence of H = h ++ [1] in R and a conjugate has the global numerator relation hq(P; D) = s H with
  D = w ℓ^k, ℓ ∤ w, then the conjugate polynomial rv(C0 :: Cs) ++ [1] has a root sequence in the same layer:
      ∃ r′, AlgClos.RootSeq ℓ (rv (C0 :: Cs) ++ [1]) G r′                                         (conj_root_layer)
  lang/LayerRho.conj_seq with integrality from lang/LayerIC.layer_int_closed and the inverses of w modulo ℓ^N
  from lang/ValSplit.unit_mod and lang/UnitPow.layer_unit_inv (one Bézout identity, no choice).
    dvd_dv, conj_root_layer
  Lean 4 core plus lang/LayerRho, lang/LayerIC, lang/UnitPow, lang/ValSplit; proofs by hand, no axioms.
-/
import lang.LayerRho
import lang.LayerIC
import lang.UnitPow
import lang.ValSplit

namespace LayerConj

open DetChain LibRing HomVal
open LibInt (intR)
open Found.Mot60 (ZTest PolT mk polRing)
open PolQuotZ (QT qRing qred Gm)
open AdjRootZ (iota)
open LocDich (intZT)
open HqEv (rv)

theorem dvd_dv (d n : Nat) (h : d ∣ n) : FTAChain.Dv d n := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, hc.trans (Nat.mul_comm d c)⟩

/-- **the conjugates of a global root have root sequences in a Dedekind layer.** -/
theorem conj_root_layer (j : Nat) (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1)
    (g0 : Int) (gs p F : List Int) (e' : Nat)
    (hI : ResField.Irr (ZMod.ring (j + 1)) (ZpField.zpField j hpr) (p.map (IntRed.rho (j + 1)).f))
    (hG : Gm intR intZT (g0 :: gs) = (polRing intR intZT).add
      (pw (polRing intR intZT) (mk intR intZT (p ++ [intR.one])) (e' + 1))
      ((polRing intR intZT).mul (mk intR intZT [Int.ofNat (j + 1 + 1)]) (mk intR intZT F)))
    (hF : LayerM.inM j (g0 :: gs) p (qred intR intZT (g0 :: gs) (mk intR intZT F)) = false)
    (h : List Int) (r : Nat → List Int) (hr : AlgClos.RootSeq (j + 2) (h ++ [intR.one]) ((g0 :: gs) ++ [intR.one]) r)
    (k w : Nat) (hw : FTAChain.Dv (j + 2) w → False) (D C0 : Int) (Cs : List Int) (P s : PolT intR intZT)
    (hrel : hq (polRing intR intZT) P (mk intR intZT [D]) 0 ((C0 :: Cs).map (fun c => mk intR intZT [c]))
      (polRing intR intZT).one = (polRing intR intZT).mul s (Gm intR intZT h))
    (hD : (iota intR intZT (g0 :: gs)).f D = (qRing intR intZT (g0 :: gs)).mul ((iota intR intZT (g0 :: gs)).f (Int.ofNat w))
      (pw (qRing intR intZT (g0 :: gs)) ((iota intR intZT (g0 :: gs)).f (Int.ofNat (j + 2))) k)) :
    Exists fun r' : Nat → List Int => AlgClos.RootSeq (j + 2) (rv (C0 :: Cs) ++ [intR.one]) ((g0 :: gs) ++ [intR.one]) r' := by
  obtain ⟨a, b, hab⟩ := ValSplit.unit_mod (j + 2) w (fun d hd => hpr d (dvd_dv d (j + 2) hd)) hw
  exact ⟨_, LayerRho.conj_seq (g0 :: gs) h j k (Int.ofNat w) D C0 Cs P s r hr hrel hD
    (fun z c c0 cs hint => LayerIC.layer_int_closed j hpr g0 gs p F e' hI hG hF z c c0 cs hint)
    (fun N => (qRing intR intZT (g0 :: gs)).mul ((iota intR intZT (g0 :: gs)).f a)
      (UnitPow.geo (qRing intR intZT (g0 :: gs)) ((qRing intR intZT (g0 :: gs)).mul ((iota intR intZT (g0 :: gs)).f b)
        ((iota intR intZT (g0 :: gs)).f (Int.ofNat (j + 2)))) N))
    (fun N => UnitPow.layer_unit_inv (g0 :: gs) a (Int.ofNat w) b (j + 2) hab N)⟩

end LayerConj

#print axioms LayerConj.dvd_dv
#print axioms LayerConj.conj_root_layer
