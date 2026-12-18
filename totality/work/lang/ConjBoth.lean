/-
  lang/ConjBoth — root sequences and pair relations of the conjugates from one choice of data, as total sequences
  with one constant (LGL P2d-0, T4, K7c, MG9d-3c-3h: the inputs hr and hrel of lang/RootPickF.pick_final). For
  pairwise distinct roots as of the monic integer polynomial rv (C0 :: Cs) ++ [1] in the number field ℚ[y]/(h), one
  list cs of conjugate data (lang/ConjList.list_choice) gives
    * a root sequence seqOf cs_i of the polynomial over the Dedekind layer for every i (as lang/ConjList.conj_list),
    * for i ≠ i2 a relation b (s_i − s_i2) = ι(d+1) + ι(ℓ^N) E at every precision N (as lang/ConjPair.conj_pair)
  (conj_both); with lang/PairCommon.common_dep one constant D serves all pairs, and with lang/PairSample.tot the
  sequences are total in the index (rsT, conj_total).
    conj_both, rsT, rsT_eq, conj_total
  Lean 4 core plus lang/ConjPair, lang/PairCommon, lang/PairSample; proofs by hand, no axioms.
-/
import lang.ConjPair
import lang.PairCommon
import lang.PairSample

namespace ConjBoth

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

/-- **one choice of conjugate data: root sequences and pair relations.** -/
theorem conj_both (j : Nat) (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1)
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
      (∀ i : Nat, ∀ hi : i < cs.length,
        AlgClos.RootSeq (j + 2) (rv (C0 :: Cs) ++ [intR.one]) ((g0 :: gs) ++ [intR.one]) (seqOf (g0 :: gs) j Cs r (cs.get ⟨i, hi⟩))) ∧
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
  refine ⟨cs, hlen, fun i hi => ?_, fun i i2 hi hi2 hii => ?_⟩
  · obtain ⟨_, hs, hvw, hab⟩ := hgood i (hia i hi) hi
    exact LayerRho.conj_seq (g0 :: gs) h j (cs.get ⟨i, hi⟩).v (Int.ofNat (cs.get ⟨i, hi⟩).w)
      (Int.ofNat ((cs.get ⟨i, hi⟩).k + 1)) C0 Cs (cs.get ⟨i, hi⟩).P.1 (cs.get ⟨i, hi⟩).s r hr hs
      (ConjDist.den_split (g0 :: gs) (j + 1 + 1) _ _ _ hvw) IC _
      (fun N => UnitPow.layer_unit_inv (g0 :: gs) _ _ _ (j + 2) hab N)
  · obtain ⟨hP, hs, hvw, hab⟩ := hgood i (hia i hi) hi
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
    exact ⟨b, E, ConjPair.pair_rep (g0 :: gs) _ _ b E _ _ hb⟩

/-- the root sequences, total in the index. -/
def rsT (g : List Int) (j : Nat) (Cs : List Int) (r : Nat → List Int) {h : List Int} (cs : List (CD h)) (i N : Nat) :
    List Int :=
  PairSample.tot cs.length (fun i hi N => seqOf g j Cs r (cs.get ⟨i, hi⟩) N) [] i N

theorem rsT_eq (g : List Int) (j : Nat) (Cs : List Int) (r : Nat → List Int) {h : List Int} (cs : List (CD h))
    (i N : Nat) (hi : i < cs.length) : rsT g j Cs r cs i N = seqOf g j Cs r (cs.get ⟨i, hi⟩) N :=
  PairSample.tot_eq cs.length (fun i hi N => seqOf g j Cs r (cs.get ⟨i, hi⟩) N) [] i N hi

/-- **total root sequences with one constant for all pair relations.** -/
theorem conj_total (j : Nat) (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1)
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
      (∀ i, i < cs.length →
        AlgClos.RootSeq (j + 2) (rv (C0 :: Cs) ++ [intR.one]) ((g0 :: gs) ++ [intR.one]) (rsT (g0 :: gs) j Cs r cs i)) ∧
      Exists fun D : Nat => ∀ i i2 : Nat, i < cs.length → i2 < cs.length → (i = i2 → False) → ∀ N : Nat,
        Exists fun b : QT intR intZT (g0 :: gs) => Exists fun E : QT intR intZT (g0 :: gs) =>
          (qRing intR intZT (g0 :: gs)).mul b ((qRing intR intZT (g0 :: gs)).add
              (qred intR intZT (g0 :: gs) (mk intR intZT (rsT (g0 :: gs) j Cs r cs i N)))
              ((qRing intR intZT (g0 :: gs)).neg (qred intR intZT (g0 :: gs) (mk intR intZT (rsT (g0 :: gs) j Cs r cs i2 N)))))
            = (qRing intR intZT (g0 :: gs)).add ((iota intR intZT (g0 :: gs)).f (Int.ofNat (D + 1)))
              ((qRing intR intZT (g0 :: gs)).mul ((iota intR intZT (g0 :: gs)).f (Int.ofNat ((j + 2) ^ N))) E) := by
  obtain ⟨cs, hlen, hroot, hpair⟩ := conj_both j hpr g0 gs p F e' hI hG hF h hIq r hr C0 Cs as has hne
  obtain ⟨D, hD⟩ := PairCommon.common_dep (g0 :: gs) cs.length
    (fun i hi N => qred intR intZT (g0 :: gs) (mk intR intZT (seqOf (g0 :: gs) j Cs r (cs.get ⟨i, hi⟩) N)))
    (fun N => (iota intR intZT (g0 :: gs)).f (Int.ofNat ((j + 2) ^ N))) hpair
  refine ⟨cs, hlen, fun i hi => ?_, D, fun i i2 hi hi2 hne N => ?_⟩
  · intro N
    rw [rsT_eq (g0 :: gs) j Cs r cs i N hi, rsT_eq (g0 :: gs) j Cs r cs i (N + 1) hi]
    exact hroot i hi N
  · obtain ⟨b, E, hb⟩ := hD i i2 hi hi2 hne N
    refine ⟨b, E, ?_⟩
    rw [rsT_eq (g0 :: gs) j Cs r cs i N hi, rsT_eq (g0 :: gs) j Cs r cs i2 N hi2]
    exact hb

end ConjBoth

#print axioms ConjBoth.conj_both
#print axioms ConjBoth.rsT
#print axioms ConjBoth.rsT_eq
#print axioms ConjBoth.conj_total
