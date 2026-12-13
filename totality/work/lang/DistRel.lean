/-
  lang/DistRel — the relation of two distinct roots lifted to ℤ[x] with a positive constant (LGL P2d-0, T4,
  Tr23f-3g, K7c, MG9c-7b-4). For distinct roots a ≠ a′ in ℚ[θ] with numerators P, P′ over k + 1, k′ + 1
  (lang/NumExist), lang/DistNum gives (P (k′+1) − P′ (k+1)) B = (k+1)(k′+1)(k″+1) in ℤ[θ]; reducing ℤ[x] → ℤ[θ]
  (lang/QuotRel.qredH) and lifting the difference (lang/ClassEqW.cg_of_qred) gives in ℤ[x]
      (P̃ (k′+1) − P̃′ (k+1)) B̃ = d + 1 + s · (h ++ [1]),    d + 1 = (k+1)(k′+1)(k″+1)              (dist_rel)
  the input hB of lang/DistSeq.dist_seq.
    dist_rel
  Lean 4 core plus lang/DistNum, lang/QuotRel; proofs by hand, no axioms.
-/
import lang.DistNum
import lang.QuotRel

namespace DistRel

open DetChain LibRing
open LibInt (intR)
open LibRat (Q ratR)
open Found.Mot60 (ZTest PolT mk polRing)
open PolQuotZ (QT qRing qred Gm)
open AdjRootZ (iota)
open QuotMap (psi quotMapH)
open KronDivZ (castH)
open RatFieldT (ratFT)
open LocDich (intZT)

/-- **distinct roots give (P̃ (k′+1) − P̃′ (k+1)) B̃ = d + 1 + s H in ℤ[x].** -/
theorem dist_rel (h : List Int) (hI : ResField.Irr ratR ratFT (h.map castH.f))
    (a a' : QT ratR ratFT.Z (h.map castH.f))
    (hne : (QuotZT.qTestZ ratR ratFT.Z (h.map castH.f)).isZ
      ((qRing ratR ratFT.Z (h.map castH.f)).add a ((qRing ratR ratFT.Z (h.map castH.f)).neg a')) = false)
    (k k' : Nat) (P P' : QT intR intZT h)
    (hP : psi intR intZT ratR ratFT.Z castH h P = (qRing ratR ratFT.Z (h.map castH.f)).mul
      (psi intR intZT ratR ratFT.Z castH h ((iota intR intZT h).f (Int.ofNat (k + 1)))) a)
    (hP' : psi intR intZT ratR ratFT.Z castH h P' = (qRing ratR ratFT.Z (h.map castH.f)).mul
      (psi intR intZT ratR ratFT.Z castH h ((iota intR intZT h).f (Int.ofNat (k' + 1)))) a') :
    Exists fun d : Nat => Exists fun B : PolT intR intZT => Exists fun s : PolT intR intZT =>
      (polRing intR intZT).mul ((polRing intR intZT).add ((polRing intR intZT).mul P.1 (mk intR intZT [Int.ofNat (k' + 1)]))
          ((polRing intR intZT).neg ((polRing intR intZT).mul P'.1 (mk intR intZT [Int.ofNat (k + 1)])))) B
        = (polRing intR intZT).add (mk intR intZT [Int.ofNat (d + 1)]) ((polRing intR intZT).mul s (Gm intR intZT h)) := by
  obtain ⟨k'', B, hB⟩ := DistNum.dist_num h hI a a' hne k k' P P' hP hP'
  refine ⟨(k + 1) * (k' + 1) * k'' + ((k + 1) * k' + k), B.1, ?_⟩
  have e3 : qred intR intZT h ((polRing intR intZT).mul ((polRing intR intZT).add
        ((polRing intR intZT).mul P.1 (mk intR intZT [Int.ofNat (k' + 1)]))
        ((polRing intR intZT).neg ((polRing intR intZT).mul P'.1 (mk intR intZT [Int.ofNat (k + 1)])))) B.1)
      = qred intR intZT h (mk intR intZT [Int.ofNat ((k + 1) * (k' + 1) * k'' + ((k + 1) * k' + k) + 1)]) := by
    show (QuotRel.qredH intR intZT h).f _ = _
    rw [(QuotRel.qredH intR intZT h).mul, (QuotRel.qredH intR intZT h).add, (QuotRel.qredH intR intZT h).mul,
      (QuotRel.qredH intR intZT h).neg, (QuotRel.qredH intR intZT h).mul]
    show (qRing intR intZT h).mul ((qRing intR intZT h).add
        ((qRing intR intZT h).mul (qred intR intZT h P.1) ((iota intR intZT h).f (Int.ofNat (k' + 1))))
        ((qRing intR intZT h).neg ((qRing intR intZT h).mul (qred intR intZT h P'.1) ((iota intR intZT h).f (Int.ofNat (k + 1))))))
        (qred intR intZT h B.1)
      = (iota intR intZT h).f (Int.ofNat ((k + 1) * (k' + 1) * k'' + ((k + 1) * k' + k) + 1))
    rw [RootSeqLayer.qred_val h P, RootSeqLayer.qred_val h P', RootSeqLayer.qred_val h B, hB,
      ← (iota intR intZT h).mul, ← (iota intR intZT h).mul]
    rfl
  exact ClassEqW.cg_of_qred intR intZT h _ _ e3

end DistRel

#print axioms DistRel.dist_rel
