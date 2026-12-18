/-
  lang/ConjBothU — the conjugate data and the pair constant chosen before the layer (LGL P2d-0, T4, K7c,
  MG9d-3c-3h). In lang/ConjBoth.conj_total the list cs of conjugate data and the pair constant D are stated after
  the Dedekind layer G = g0 :: gs, although the proof uses G only for the root sequences and for the relations at
  each precision: cs comes from lang/ConjList.list_choice on the roots as, and each pair constant from
  lang/DistRel.dist_rel, which sees only h and the numerators. Here the quantifiers are exchanged: one list cs
  and, for each pair, one d serve every layer (LayH: the hypotheses of the layer) and every root sequence of h over
  it (conj_both_u); with lang/PairCommon.common_list one D serves every pair and every layer (conj_total_u). So the
  precision of the local factorization can be chosen from D before the layer G is fixed.
    LayH, PRel, conj_both_u, conj_total_u
  Lean 4 core plus lang/ConjBoth; proofs by hand, no axioms.
-/
import lang.ConjBoth

namespace ConjBothU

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
open ConjBoth (rsT rsT_eq)

/-- the hypotheses on a Dedekind layer g0 :: gs (lang/LayerIC.layer_int_closed). -/
def LayH (j : Nat) (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (g0 : Int) (gs p F : List Int)
    (e' : Nat) : Prop :=
  ResField.Irr (ZMod.ring (j + 1)) (ZpField.zpField j hpr) (p.map (IntRed.rho (j + 1)).f) ∧
    Gm intR intZT (g0 :: gs) = (polRing intR intZT).add
      (pw (polRing intR intZT) (mk intR intZT (p ++ [intR.one])) (e' + 1))
      ((polRing intR intZT).mul (mk intR intZT [Int.ofNat (j + 1 + 1)]) (mk intR intZT F)) ∧
    LayerM.inM j (g0 :: gs) p (qred intR intZT (g0 :: gs) (mk intR intZT F)) = false

/-- the pair relation b (x − y) = ι(d + 1) + ι((j+2)^N) E in the layer g. -/
def PRel (g : List Int) (j : Nat) (x y : List Int) (d N : Nat) : Prop :=
  Exists fun b : QT intR intZT g => Exists fun E : QT intR intZT g =>
    (qRing intR intZT g).mul b ((qRing intR intZT g).add (qred intR intZT g (mk intR intZT x))
        ((qRing intR intZT g).neg (qred intR intZT g (mk intR intZT y))))
      = (qRing intR intZT g).add ((iota intR intZT g).f (Int.ofNat (d + 1)))
        ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat ((j + 2) ^ N))) E)

/-- **one list of conjugate data and one constant per pair for every layer.** -/
theorem conj_both_u (j : Nat) (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1)
    (h : List Int) (hIq : ResField.Irr ratR ratFT (h.map castH.f))
    (C0 : Int) (Cs : List Int) (as : List (QT ratR ratFT.Z (h.map castH.f)))
    (has : ∀ i : Nat, ∀ hi : i < as.length, ev (qRing ratR ratFT.Z (h.map castH.f))
      (rv (((C0 :: Cs).map (iota intR intZT h).f).map (quotMapH intR intZT ratR ratFT.Z castH h).f)
        ++ [(qRing ratR ratFT.Z (h.map castH.f)).one]) (as.get ⟨i, hi⟩) = (qRing ratR ratFT.Z (h.map castH.f)).zero)
    (hne : ∀ i i2 : Nat, ∀ hi : i < as.length, ∀ hi2 : i2 < as.length, (i = i2 → False) →
      (QuotZT.qTestZ ratR ratFT.Z (h.map castH.f)).isZ ((qRing ratR ratFT.Z (h.map castH.f)).add (as.get ⟨i, hi⟩)
        ((qRing ratR ratFT.Z (h.map castH.f)).neg (as.get ⟨i2, hi2⟩))) = false) :
    Exists fun cs : List (CD h) => cs.length = as.length ∧
      (∀ (g0 : Int) (gs p F : List Int) (e' : Nat), LayH j hpr g0 gs p F e' →
        ∀ r : Nat → List Int, AlgClos.RootSeq (j + 2) (h ++ [intR.one]) ((g0 :: gs) ++ [intR.one]) r →
        ∀ i : Nat, ∀ hi : i < cs.length,
          AlgClos.RootSeq (j + 2) (rv (C0 :: Cs) ++ [intR.one]) ((g0 :: gs) ++ [intR.one]) (seqOf (g0 :: gs) j Cs r (cs.get ⟨i, hi⟩))) ∧
      ∀ i i2 : Nat, ∀ hi : i < cs.length, ∀ hi2 : i2 < cs.length, (i = i2 → False) → Exists fun d : Nat =>
        ∀ (g0 : Int) (gs p F : List Int) (e' : Nat), LayH j hpr g0 gs p F e' →
        ∀ r : Nat → List Int, AlgClos.RootSeq (j + 2) (h ++ [intR.one]) ((g0 :: gs) ++ [intR.one]) r →
        ∀ N : Nat, PRel (g0 :: gs) j (seqOf (g0 :: gs) j Cs r (cs.get ⟨i, hi⟩) N)
          (seqOf (g0 :: gs) j Cs r (cs.get ⟨i2, hi2⟩) N) d N := by
  obtain ⟨cs, hlen, hgood⟩ := list_choice (Good j h C0 Cs) as
    (fun i hi => good_exists j hpr h C0 Cs (as.get ⟨i, hi⟩) (has i hi))
  have hia : ∀ i, i < cs.length → i < as.length := fun i hi => by
    rw [← hlen]
    exact hi
  refine ⟨cs, hlen, fun g0 gs p F e' hL r hr i hi => ?_, fun i i2 hi hi2 hii => ?_⟩
  · have IC := fun z c c0 cs' hint => LayerIC.layer_int_closed j hpr g0 gs p F e' hL.1 hL.2.1 hL.2.2 z c c0 cs' hint
    obtain ⟨_, hs, hvw, hab⟩ := hgood i (hia i hi) hi
    exact LayerRho.conj_seq (g0 :: gs) h j (cs.get ⟨i, hi⟩).v (Int.ofNat (cs.get ⟨i, hi⟩).w)
      (Int.ofNat ((cs.get ⟨i, hi⟩).k + 1)) C0 Cs (cs.get ⟨i, hi⟩).P.1 (cs.get ⟨i, hi⟩).s r hr hs
      (ConjDist.den_split (g0 :: gs) (j + 1 + 1) _ _ _ hvw) IC _
      (fun N => UnitPow.layer_unit_inv (g0 :: gs) _ _ _ (j + 2) hab N)
  · obtain ⟨hP, hs, hvw, hab⟩ := hgood i (hia i hi) hi
    obtain ⟨hP2, hs2, hvw2, hab2⟩ := hgood i2 (hia i2 hi2) hi2
    obtain ⟨d, B, s3, hB⟩ := DistRel.dist_rel h hIq _ _ (hne i i2 (hia i hi) (hia i2 hi2) hii) _ _ _ _ hP hP2
    refine ⟨d, fun g0 gs p F e' hL r hr N => ?_⟩
    have IC := fun z c c0 cs' hint => LayerIC.layer_int_closed j hpr g0 gs p F e' hL.1 hL.2.1 hL.2.2 z c c0 cs' hint
    obtain ⟨b, E, hb⟩ := PairSeq.pair_seq (g0 :: gs) h j r hr IC C0 Cs
      (cs.get ⟨i, hi⟩).v (Int.ofNat (cs.get ⟨i, hi⟩).w) (Int.ofNat ((cs.get ⟨i, hi⟩).k + 1)) (cs.get ⟨i, hi⟩).P.1
      (cs.get ⟨i, hi⟩).s hs (ConjDist.den_split (g0 :: gs) (j + 1 + 1) _ _ _ hvw) _
      (fun N => UnitPow.layer_unit_inv (g0 :: gs) _ _ _ (j + 2) hab N)
      (cs.get ⟨i2, hi2⟩).v (Int.ofNat (cs.get ⟨i2, hi2⟩).w) (Int.ofNat ((cs.get ⟨i2, hi2⟩).k + 1)) (cs.get ⟨i2, hi2⟩).P.1
      (cs.get ⟨i2, hi2⟩).s hs2 (ConjDist.den_split (g0 :: gs) (j + 1 + 1) _ _ _ hvw2) _
      (fun N => UnitPow.layer_unit_inv (g0 :: gs) _ _ _ (j + 2) hab2 N)
      B s3 d N hB
    exact ⟨b, E, ConjPair.pair_rep (g0 :: gs) _ _ b E _ _ hb⟩

/-- **total root sequences and one pair constant D, both chosen before the layer.** -/
theorem conj_total_u (j : Nat) (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1)
    (h : List Int) (hIq : ResField.Irr ratR ratFT (h.map castH.f))
    (C0 : Int) (Cs : List Int) (as : List (QT ratR ratFT.Z (h.map castH.f)))
    (has : ∀ i : Nat, ∀ hi : i < as.length, ev (qRing ratR ratFT.Z (h.map castH.f))
      (rv (((C0 :: Cs).map (iota intR intZT h).f).map (quotMapH intR intZT ratR ratFT.Z castH h).f)
        ++ [(qRing ratR ratFT.Z (h.map castH.f)).one]) (as.get ⟨i, hi⟩) = (qRing ratR ratFT.Z (h.map castH.f)).zero)
    (hne : ∀ i i2 : Nat, ∀ hi : i < as.length, ∀ hi2 : i2 < as.length, (i = i2 → False) →
      (QuotZT.qTestZ ratR ratFT.Z (h.map castH.f)).isZ ((qRing ratR ratFT.Z (h.map castH.f)).add (as.get ⟨i, hi⟩)
        ((qRing ratR ratFT.Z (h.map castH.f)).neg (as.get ⟨i2, hi2⟩))) = false) :
    Exists fun cs : List (CD h) => cs.length = as.length ∧
      (∀ (g0 : Int) (gs p F : List Int) (e' : Nat), LayH j hpr g0 gs p F e' →
        ∀ r : Nat → List Int, AlgClos.RootSeq (j + 2) (h ++ [intR.one]) ((g0 :: gs) ++ [intR.one]) r →
        ∀ i, i < cs.length →
          AlgClos.RootSeq (j + 2) (rv (C0 :: Cs) ++ [intR.one]) ((g0 :: gs) ++ [intR.one]) (rsT (g0 :: gs) j Cs r cs i)) ∧
      Exists fun D : Nat =>
        ∀ (g0 : Int) (gs p F : List Int) (e' : Nat), LayH j hpr g0 gs p F e' →
        ∀ r : Nat → List Int, AlgClos.RootSeq (j + 2) (h ++ [intR.one]) ((g0 :: gs) ++ [intR.one]) r →
        ∀ i i2 : Nat, i < cs.length → i2 < cs.length → (i = i2 → False) → ∀ N : Nat,
          PRel (g0 :: gs) j (rsT (g0 :: gs) j Cs r cs i N) (rsT (g0 :: gs) j Cs r cs i2 N) D N := by
  obtain ⟨cs, hlen, hroot, hpair⟩ := conj_both_u j hpr h hIq C0 Cs as has hne
  obtain ⟨D, hD⟩ := PairCommon.common_list
    (fun d q => ∀ hi : q.1 < cs.length, ∀ hi2 : q.2 < cs.length, (q.1 = q.2 → False) →
      ∀ (g0 : Int) (gs p F : List Int) (e' : Nat), LayH j hpr g0 gs p F e' →
      ∀ r : Nat → List Int, AlgClos.RootSeq (j + 2) (h ++ [intR.one]) ((g0 :: gs) ++ [intR.one]) r →
      ∀ N : Nat, PRel (g0 :: gs) j (seqOf (g0 :: gs) j Cs r (cs.get ⟨q.1, hi⟩) N)
        (seqOf (g0 :: gs) j Cs r (cs.get ⟨q.2, hi2⟩) N) d N)
    (fun d D c q hc hr hi hi2 hne g0 gs p F e' hL r hrr N => by
      obtain ⟨b, E, hb⟩ := hr hi hi2 hne g0 gs p F e' hL r hrr N
      exact ⟨_, _, PairCommon.rel_mono (g0 :: gs) _ _ E b d D c hc hb⟩)
    (PairCommon.allP cs.length cs.length)
    (fun q _ => by
      cases Nat.decLt q.1 cs.length with
      | isFalse h1 => exact ⟨0, fun hi _ _ => (h1 hi).elim⟩
      | isTrue h1 =>
        cases Nat.decLt q.2 cs.length with
        | isFalse h2 => exact ⟨0, fun _ hi2 _ => (h2 hi2).elim⟩
        | isTrue h2 =>
          cases Nat.decEq q.1 q.2 with
          | isTrue e => exact ⟨0, fun _ _ hne => (hne e).elim⟩
          | isFalse ne =>
            obtain ⟨d, hd⟩ := hpair q.1 q.2 h1 h2 ne
            exact ⟨d, fun _ _ _ => hd⟩)
  refine ⟨cs, hlen, fun g0 gs p F e' hL r hr i hi => ?_, D, fun g0 gs p F e' hL r hr i i2 hi hi2 hne N => ?_⟩
  · intro N
    rw [rsT_eq (g0 :: gs) j Cs r cs i N hi, rsT_eq (g0 :: gs) j Cs r cs i (N + 1) hi]
    exact hroot g0 gs p F e' hL r hr i hi N
  · rw [rsT_eq (g0 :: gs) j Cs r cs i N hi, rsT_eq (g0 :: gs) j Cs r cs i2 N hi2]
    exact hD (i, i2) (PairCommon.mem_all cs.length cs.length i i2 hi hi2) hi hi2 hne g0 gs p F e' hL r hr N

end ConjBothU

#print axioms ConjBothU.LayH
#print axioms ConjBothU.PRel
#print axioms ConjBothU.conj_both_u
#print axioms ConjBothU.conj_total_u
