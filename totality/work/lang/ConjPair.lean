/-
  lang/ConjPair — the conjugate root sequences of lang/ConjList satisfy a pair relation at every precision (LGL
  P2d-0, T4, K7c, MG9d-3c-3h, toward the hypotheses hlG, hlB of lang/RootIdx.pick_idx_int through lang/PairIdx).
  In the setting of ConjList.conj_list, for distinct conjugates i ≠ i2 there is d with, for every N,
      b (x_i,N − x_i2,N) = ι(d + 1) + ι(ℓ^N) E,      x_i,N = reduced term N of seqOf c_i              (conj_pair)
  the same choice of data as conj_list, with lang/PairSeq.pair_seq in place of lang/DistSeq.dist_seq; the terms of
  pair_seq are read back as reduced representatives by lang/RootSeqLayer.qred_rep (pair_rep).
    pair_rep, conj_pair
  Lean 4 core plus lang/ConjList, lang/PairSeq, lang/RootSeqLayer; proofs by hand, no axioms.
-/
import lang.ConjList
import lang.PairSeq
import lang.RootSeqLayer
import lib.RingTac

namespace ConjPair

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
open ConjList (CD Good seqOf list_choice good_exists)

/-- a pair relation between layer elements, read on their reduced representatives. -/
theorem pair_rep (g : List Int) (x y b E D m : QT intR intZT g)
    (h : (qRing intR intZT g).mul b ((qRing intR intZT g).add x ((qRing intR intZT g).neg y))
      = (qRing intR intZT g).add D ((qRing intR intZT g).mul m E)) :
    (qRing intR intZT g).mul b ((qRing intR intZT g).add (qred intR intZT g (mk intR intZT x.1.1))
        ((qRing intR intZT g).neg (qred intR intZT g (mk intR intZT y.1.1))))
      = (qRing intR intZT g).add D ((qRing intR intZT g).mul m E) := by
  rw [RootSeqLayer.qred_rep, RootSeqLayer.qred_rep]
  exact h

/-- **the conjugate root sequences satisfy a pair relation at every precision.** -/
theorem conj_pair (j : Nat) (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1)
    (g0 : Int) (gs p F : List Int) (e' : Nat)
    (hI : ResField.Irr (ZMod.ring (j + 1)) (ZpField.zpField j hpr) (p.map (IntRed.rho (j + 1)).f))
    (hG : Gm intR intZT (g0 :: gs) = (polRing intR intZT).add
      (pw (polRing intR intZT) (mk intR intZT (p ++ [intR.one])) (e' + 1))
      ((polRing intR intZT).mul (mk intR intZT [Int.ofNat (j + 1 + 1)]) (mk intR intZT F)))
    (hF : LayerM.inM j (g0 :: gs) p (qred intR intZT (g0 :: gs) (mk intR intZT F)) = false)
    (h : List Int) (hIq : ResField.Irr ratR ratFT (h.map castH.f))
    (r : Nat → List Int) (hr : AlgClos.RootSeq (j + 2) (h ++ [intR.one]) ((g0 :: gs) ++ [intR.one]) r)
    (C0 : Int) (Cs : List Int) (as : List (QT ratR ratFT.Z (h.map castH.f)))
    (has : ∀ i : Nat, ∀ hi : i < as.length, ev (qRing ratR ratFT.Z (h.map castH.f))
      (rv (((C0 :: Cs).map (iota intR intZT h).f).map (quotMapH intR intZT ratR ratFT.Z castH h).f)
        ++ [(qRing ratR ratFT.Z (h.map castH.f)).one]) (as.get ⟨i, hi⟩) = (qRing ratR ratFT.Z (h.map castH.f)).zero)
    (hne : ∀ i i2 : Nat, ∀ hi : i < as.length, ∀ hi2 : i2 < as.length, (i = i2 → False) →
      (QuotZT.qTestZ ratR ratFT.Z (h.map castH.f)).isZ ((qRing ratR ratFT.Z (h.map castH.f)).add (as.get ⟨i, hi⟩)
        ((qRing ratR ratFT.Z (h.map castH.f)).neg (as.get ⟨i2, hi2⟩))) = false) :
    Exists fun cs : List (CD h) => cs.length = as.length ∧
      ∀ i i2 : Nat, ∀ hi : i < cs.length, ∀ hi2 : i2 < cs.length, (i = i2 → False) →
        Exists fun d : Nat => ∀ N : Nat, Exists fun b : QT intR intZT (g0 :: gs) => Exists fun E : QT intR intZT (g0 :: gs) =>
          (qRing intR intZT (g0 :: gs)).mul b ((qRing intR intZT (g0 :: gs)).add
              (qred intR intZT (g0 :: gs) (mk intR intZT (seqOf (g0 :: gs) j Cs r (cs.get ⟨i, hi⟩) N)))
              ((qRing intR intZT (g0 :: gs)).neg
                (qred intR intZT (g0 :: gs) (mk intR intZT (seqOf (g0 :: gs) j Cs r (cs.get ⟨i2, hi2⟩) N)))))
            = (qRing intR intZT (g0 :: gs)).add ((iota intR intZT (g0 :: gs)).f (Int.ofNat (d + 1)))
              ((qRing intR intZT (g0 :: gs)).mul ((iota intR intZT (g0 :: gs)).f (Int.ofNat ((j + 2) ^ N))) E) := by
  obtain ⟨cs, hlen, hgood⟩ := list_choice (Good j h C0 Cs) as
    (fun i hi => good_exists j hpr h C0 Cs (as.get ⟨i, hi⟩) (has i hi))
  have IC := fun z c c0 cs hint => LayerIC.layer_int_closed j hpr g0 gs p F e' hI hG hF z c c0 cs hint
  have hia : ∀ i, i < cs.length → i < as.length := fun i hi => by
    rw [← hlen]
    exact hi
  refine ⟨cs, hlen, fun i i2 hi hi2 hii => ?_⟩
  obtain ⟨hP, hs, hvw, hab⟩ := hgood i (hia i hi) hi
  obtain ⟨hP2, hs2, hvw2, hab2⟩ := hgood i2 (hia i2 hi2) hi2
  obtain ⟨d, B, s3, hB⟩ := DistRel.dist_rel h hIq _ _ (hne i i2 (hia i hi) (hia i2 hi2) hii) _ _ _ _ hP hP2
  refine ⟨d, fun N => ?_⟩
  obtain ⟨b, E, hb⟩ := PairSeq.pair_seq (g0 :: gs) h j r hr IC C0 Cs
    (cs.get ⟨i, hi⟩).v (Int.ofNat (cs.get ⟨i, hi⟩).w) (Int.ofNat ((cs.get ⟨i, hi⟩).k + 1)) (cs.get ⟨i, hi⟩).P.1
    (cs.get ⟨i, hi⟩).s hs (ConjDist.den_split (g0 :: gs) (j + 1 + 1) _ _ _ hvw) _
    (fun N => UnitPow.layer_unit_inv (g0 :: gs) _ _ _ (j + 2) hab N)
    (cs.get ⟨i2, hi2⟩).v (Int.ofNat (cs.get ⟨i2, hi2⟩).w) (Int.ofNat ((cs.get ⟨i2, hi2⟩).k + 1)) (cs.get ⟨i2, hi2⟩).P.1
    (cs.get ⟨i2, hi2⟩).s hs2 (ConjDist.den_split (g0 :: gs) (j + 1 + 1) _ _ _ hvw2) _
    (fun N => UnitPow.layer_unit_inv (g0 :: gs) _ _ _ (j + 2) hab2 N)
    B s3 d N hB
  exact ⟨b, E, pair_rep (g0 :: gs) _ _ b E _ _ hb⟩

end ConjPair

#print axioms ConjPair.pair_rep
#print axioms ConjPair.conj_pair
