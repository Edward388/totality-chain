/-
  lang/ConjDist — two distinct roots in the number field give two distinct root sequences in a Dedekind layer
  (LGL P2d-0, T4, Tr23f-3g, K7c, MG9c-7b-5). With the layer R = ℤ[y]/(G), G = (g0 :: gs) ++ [1], passing Dedekind's
  criterion and a root sequence r in R of H = h ++ [1] (h ++ [1] irreducible over ℚ), let a ≠ a′ in ℚ[θ] be roots of
  the monic integer polynomial Q = rv(C0 :: Cs) ++ [1]. A numerator P of a with ψ(P) = (k + 1) a gives the relation
  hq(P̃; k + 1) = s H in ℤ[x] (rel_of_num, as in lang/ConjNum); with k + 1 = ℓ^v w (lang/ValSplit) and the inverses
  of w modulo ℓ^N (lang/UnitPow), lang/LayerRho.conj_seq gives root sequences of Q for a and a′, and
  lang/DistRel with lang/DistSeq shows they are distinct                                           (conj_dist)
    rel_of_num, conj_dist
  Lean 4 core plus lang/ConjNum, lang/LayerConj, lang/DistRel, lang/DistSeq; proofs by hand, no axioms.
-/
import lang.ConjNum
import lang.LayerConj
import lang.DistRel
import lang.DistSeq

namespace ConjDist

open DetChain LibRing HomVal
open LibInt (intR)
open LibRat (Q ratR)
open LibPoly (ev)
open Found.Mot60 (ZTest PolT mk polRing)
open PolQuotZ (QT qRing qred Gm)
open AdjRootZ (iota)
open QuotMap (psi quotMapH)
open KronDivZ (castH)
open RatFieldT (ratFT)
open LocDich (intZT)
open HqEv (rv)

/-- **a given numerator of a root satisfies a relation in ℤ[x].** -/
theorem rel_of_num (h : List Int) (C0 : Int) (Cs : List Int) (a : QT ratR ratFT.Z (h.map castH.f))
    (ha : ev (qRing ratR ratFT.Z (h.map castH.f))
      (rv (((C0 :: Cs).map (iota intR intZT h).f).map (quotMapH intR intZT ratR ratFT.Z castH h).f)
        ++ [(qRing ratR ratFT.Z (h.map castH.f)).one]) a = (qRing ratR ratFT.Z (h.map castH.f)).zero)
    (k : Nat) (P : QT intR intZT h)
    (hP : psi intR intZT ratR ratFT.Z castH h P = (qRing ratR ratFT.Z (h.map castH.f)).mul
      (psi intR intZT ratR ratFT.Z castH h ((iota intR intZT h).f (Int.ofNat (k + 1)))) a) :
    Exists fun s : PolT intR intZT =>
      hq (polRing intR intZT) P.1 (mk intR intZT [Int.ofNat (k + 1)]) 0 ((C0 :: Cs).map (fun c => mk intR intZT [c]))
        (polRing intR intZT).one = (polRing intR intZT).mul s (Gm intR intZT h) := by
  have e := NumRel.num_rel_q intR intZT ratR ratFT.Z castH h ConjNum.cast_inj P ((iota intR intZT h).f (Int.ofNat (k + 1))) a
    ((C0 :: Cs).map (iota intR intZT h).f) hP ha
  have e' : hq (qRing intR intZT h) (qred intR intZT h P.1) (qred intR intZT h (mk intR intZT [Int.ofNat (k + 1)])) 0
      (((C0 :: Cs).map (fun c => mk intR intZT [c])).map (qred intR intZT h)) (qRing intR intZT h).one
      = (qRing intR intZT h).zero := by
    rw [ConjNum.map_qred, RootSeqLayer.qred_val]
    exact e
  exact QuotRel.rel_lift intR intZT h P.1 (mk intR intZT [Int.ofNat (k + 1)])
    ((C0 :: Cs).map (fun c => mk intR intZT [c])) e'

/-- ι(k + 1) = ι(w) · ι(ℓ)^v when k + 1 = ℓ^v w. -/
theorem den_split (g : List Int) (l k v w : Nat) (hvw : k + 1 = l ^ v * w) :
    (iota intR intZT g).f (Int.ofNat (k + 1)) = (qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat w))
      (pw (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat l)) v) := by
  have e1 : (iota intR intZT g).f (Int.ofNat (k + 1))
      = (iota intR intZT g).f (intR.mul (Int.ofNat (l ^ v)) (Int.ofNat w)) := by
    rw [hvw]
    all_goals rfl
  rw [e1, (iota intR intZT g).mul, RootSeqLayer.iota_pow g l v]
  exact (qRing intR intZT g).mul_comm _ _

/-- **two distinct roots in the number field have distinct root sequences in a Dedekind layer.** -/
theorem conj_dist (j : Nat) (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1)
    (g0 : Int) (gs p F : List Int) (e' : Nat)
    (hI : ResField.Irr (ZMod.ring (j + 1)) (ZpField.zpField j hpr) (p.map (IntRed.rho (j + 1)).f))
    (hG : Gm intR intZT (g0 :: gs) = (polRing intR intZT).add
      (pw (polRing intR intZT) (mk intR intZT (p ++ [intR.one])) (e' + 1))
      ((polRing intR intZT).mul (mk intR intZT [Int.ofNat (j + 1 + 1)]) (mk intR intZT F)))
    (hF : LayerM.inM j (g0 :: gs) p (qred intR intZT (g0 :: gs) (mk intR intZT F)) = false)
    (h : List Int) (hIq : ResField.Irr ratR ratFT (h.map castH.f))
    (r : Nat → List Int) (hr : AlgClos.RootSeq (j + 2) (h ++ [intR.one]) ((g0 :: gs) ++ [intR.one]) r)
    (C0 : Int) (Cs : List Int) (a a' : QT ratR ratFT.Z (h.map castH.f))
    (ha : ev (qRing ratR ratFT.Z (h.map castH.f))
      (rv (((C0 :: Cs).map (iota intR intZT h).f).map (quotMapH intR intZT ratR ratFT.Z castH h).f)
        ++ [(qRing ratR ratFT.Z (h.map castH.f)).one]) a = (qRing ratR ratFT.Z (h.map castH.f)).zero)
    (ha' : ev (qRing ratR ratFT.Z (h.map castH.f))
      (rv (((C0 :: Cs).map (iota intR intZT h).f).map (quotMapH intR intZT ratR ratFT.Z castH h).f)
        ++ [(qRing ratR ratFT.Z (h.map castH.f)).one]) a' = (qRing ratR ratFT.Z (h.map castH.f)).zero)
    (hne : (QuotZT.qTestZ ratR ratFT.Z (h.map castH.f)).isZ
      ((qRing ratR ratFT.Z (h.map castH.f)).add a ((qRing ratR ratFT.Z (h.map castH.f)).neg a')) = false) :
    Exists fun r1 : Nat → List Int => Exists fun r2 : Nat → List Int =>
      AlgClos.RootSeq (j + 2) (rv (C0 :: Cs) ++ [intR.one]) ((g0 :: gs) ++ [intR.one]) r1 ∧
      AlgClos.RootSeq (j + 2) (rv (C0 :: Cs) ++ [intR.one]) ((g0 :: gs) ++ [intR.one]) r2 ∧
      AlgClos.DistinctSeq (j + 2) ((g0 :: gs) ++ [intR.one]) r1 r2 := by
  obtain ⟨k, P, hP⟩ := NumExist.num_exists h a
  obtain ⟨k2, P2, hP2⟩ := NumExist.num_exists h a'
  obtain ⟨s, hs⟩ := rel_of_num h C0 Cs a ha k P hP
  obtain ⟨s2, hs2⟩ := rel_of_num h C0 Cs a' ha' k2 P2 hP2
  obtain ⟨v, w, hvw, hw⟩ := ValSplit.val_split j (k + 1) (Nat.succ_pos k)
  obtain ⟨v2, w2, hvw2, hw2⟩ := ValSplit.val_split j (k2 + 1) (Nat.succ_pos k2)
  obtain ⟨A, Bz, hab⟩ := ValSplit.unit_mod (j + 2) w (fun d hd => hpr d (LayerConj.dvd_dv d (j + 2) hd)) hw
  obtain ⟨A2, Bz2, hab2⟩ := ValSplit.unit_mod (j + 2) w2 (fun d hd => hpr d (LayerConj.dvd_dv d (j + 2) hd)) hw2
  obtain ⟨d, B, s3, hB⟩ := DistRel.dist_rel h hIq a a' hne k k2 P P2 hP hP2
  have hD := den_split (g0 :: gs) (j + 1 + 1) k v w hvw
  have hD2 := den_split (g0 :: gs) (j + 1 + 1) k2 v2 w2 hvw2
  have IC := fun z c c0 cs hint => LayerIC.layer_int_closed j hpr g0 gs p F e' hI hG hF z c c0 cs hint
  exact ⟨_, _,
    LayerRho.conj_seq (g0 :: gs) h j v (Int.ofNat w) (Int.ofNat (k + 1)) C0 Cs P.1 s r hr hs hD IC _
      (fun N => UnitPow.layer_unit_inv (g0 :: gs) A (Int.ofNat w) Bz (j + 2) hab N),
    LayerRho.conj_seq (g0 :: gs) h j v2 (Int.ofNat w2) (Int.ofNat (k2 + 1)) C0 Cs P2.1 s2 r hr hs2 hD2 IC _
      (fun N => UnitPow.layer_unit_inv (g0 :: gs) A2 (Int.ofNat w2) Bz2 (j + 2) hab2 N),
    DistSeq.dist_seq (g0 :: gs) h (Nat.succ_le_succ (Nat.zero_le _)) j r hr IC C0 Cs
      v (Int.ofNat w) (Int.ofNat (k + 1)) P.1 s hs hD _
      (fun N => UnitPow.layer_unit_inv (g0 :: gs) A (Int.ofNat w) Bz (j + 2) hab N)
      v2 (Int.ofNat w2) (Int.ofNat (k2 + 1)) P2.1 s2 hs2 hD2 _
      (fun N => UnitPow.layer_unit_inv (g0 :: gs) A2 (Int.ofNat w2) Bz2 (j + 2) hab2 N)
      B s3 d hB⟩

end ConjDist

#print axioms ConjDist.rel_of_num
#print axioms ConjDist.den_split
#print axioms ConjDist.conj_dist
