/-
  lang/ConjList — a list of distinct roots in the number field gives a list of pairwise distinct root sequences in
  a Dedekind layer (LGL P2d-0, T4, Tr23f-3g, K7c, MG9c-7b-6). The data attached to a root a (CD, Good): a numerator
  P with ψ(P) = (k + 1) a, the relation hq(P̃; k + 1) = s H in ℤ[x], the split k + 1 = ℓ^v w and a Bézout identity
  A w + B ℓ = 1. Data exist for every root (good_exists), are chosen along a finite list without any choice
  principle (list_choice, induction on the list), and give the explicit root sequence seqOf of lang/LayerRho.conj_seq.
  For roots a_1, …, a_n of Q = rv(C0 :: Cs) ++ [1] that are pairwise distinct, the sequences are root sequences of Q
  in the layer and pairwise distinct (lang/DistRel, lang/DistSeq)                                   (conj_list)
    CD, Good, seqOf, good_exists, list_choice, conj_list
  Lean 4 core plus lang/ConjDist; proofs by hand, no axioms.
-/
import lang.ConjDist

namespace ConjList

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

/-- the data attached to a root. -/
structure CD (h : List Int) where
  k : Nat
  P : QT intR intZT h
  s : PolT intR intZT
  v : Nat
  w : Nat
  A : Int
  B : Int

/-- the data are good for the root a. -/
def Good (j : Nat) (h : List Int) (C0 : Int) (Cs : List Int) (a : QT ratR ratFT.Z (h.map castH.f)) (c : CD h) : Prop :=
  psi intR intZT ratR ratFT.Z castH h c.P = (qRing ratR ratFT.Z (h.map castH.f)).mul
      (psi intR intZT ratR ratFT.Z castH h ((iota intR intZT h).f (Int.ofNat (c.k + 1)))) a ∧
    hq (polRing intR intZT) c.P.1 (mk intR intZT [Int.ofNat (c.k + 1)]) 0 ((C0 :: Cs).map (fun c => mk intR intZT [c]))
      (polRing intR intZT).one = (polRing intR intZT).mul c.s (Gm intR intZT h) ∧
    c.k + 1 = (j + 1 + 1) ^ c.v * c.w ∧
    c.A * Int.ofNat c.w + c.B * Int.ofNat (j + 2) = 1

/-- the root sequence built from the data. -/
def seqOf (g : List Int) (j : Nat) (Cs : List Int) (r : Nat → List Int) {h : List Int} (c : CD h) : Nat → List Int :=
  fun N => ((qRing intR intZT g).mul
    ((qRing intR intZT g).mul ((iota intR intZT g).f c.A)
      (UnitPow.geo (qRing intR intZT g) ((qRing intR intZT g).mul ((iota intR intZT g).f c.B)
        ((iota intR intZT g).f (Int.ofNat (j + 2)))) N))
    (ConjRootSeq.dvk (LayerDiv.dvL g (j + 2)) c.v
      ((LayerHz.phi g (qred intR intZT g (mk intR intZT (r (c.v * (Cs.length + 1) + N))))).f c.P.1))).1.1

/-- **every root has good data.** -/
theorem good_exists (j : Nat) (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1)
    (h : List Int) (C0 : Int) (Cs : List Int) (a : QT ratR ratFT.Z (h.map castH.f))
    (ha : ev (qRing ratR ratFT.Z (h.map castH.f))
      (rv (((C0 :: Cs).map (iota intR intZT h).f).map (quotMapH intR intZT ratR ratFT.Z castH h).f)
        ++ [(qRing ratR ratFT.Z (h.map castH.f)).one]) a = (qRing ratR ratFT.Z (h.map castH.f)).zero) :
    Exists fun c : CD h => Good j h C0 Cs a c := by
  obtain ⟨k, P, hP⟩ := NumExist.num_exists h a
  obtain ⟨s, hs⟩ := ConjDist.rel_of_num h C0 Cs a ha k P hP
  obtain ⟨v, w, hvw, hw⟩ := ValSplit.val_split j (k + 1) (Nat.succ_pos k)
  obtain ⟨A, B, hab⟩ := ValSplit.unit_mod (j + 2) w (fun d hd => hpr d (LayerConj.dvd_dv d (j + 2) hd)) hw
  exact ⟨⟨k, P, s, v, w, A, B⟩, hP, hs, hvw, hab⟩

/-- **choosing along a finite list.** -/
theorem list_choice {α β : Type} (Pr : α → β → Prop) : ∀ as : List α,
    (∀ i : Nat, ∀ hi : i < as.length, Exists fun b : β => Pr (as.get ⟨i, hi⟩) b) →
    Exists fun bs : List β => bs.length = as.length ∧
      ∀ i : Nat, ∀ hi : i < as.length, ∀ hb : i < bs.length, Pr (as.get ⟨i, hi⟩) (bs.get ⟨i, hb⟩)
  | [], _ => ⟨[], rfl, fun _ hi _ => absurd hi (Nat.not_lt_zero _)⟩
  | a :: as, hex => by
    obtain ⟨b, hb⟩ := hex 0 (Nat.succ_pos _)
    obtain ⟨bs, hlen, hbs⟩ := list_choice Pr as (fun i hi => hex (i + 1) (Nat.succ_lt_succ hi))
    refine ⟨b :: bs, congrArg Nat.succ hlen, fun i hi hb' => ?_⟩
    cases i with
    | zero => exact hb
    | succ i => exact hbs i (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hb')

/-- **pairwise distinct roots in the number field give pairwise distinct root sequences in a Dedekind layer.** -/
theorem conj_list (j : Nat) (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1)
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
        AlgClos.DistinctSeq (j + 2) ((g0 :: gs) ++ [intR.one])
          (seqOf (g0 :: gs) j Cs r (cs.get ⟨i, hi⟩)) (seqOf (g0 :: gs) j Cs r (cs.get ⟨i2, hi2⟩)) := by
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
    exact DistSeq.dist_seq (g0 :: gs) h (Nat.succ_le_succ (Nat.zero_le _)) j r hr IC C0 Cs
      (cs.get ⟨i, hi⟩).v (Int.ofNat (cs.get ⟨i, hi⟩).w) (Int.ofNat ((cs.get ⟨i, hi⟩).k + 1)) (cs.get ⟨i, hi⟩).P.1
      (cs.get ⟨i, hi⟩).s hs (ConjDist.den_split (g0 :: gs) (j + 1 + 1) _ _ _ hvw) _
      (fun N => UnitPow.layer_unit_inv (g0 :: gs) _ _ _ (j + 2) hab N)
      (cs.get ⟨i2, hi2⟩).v (Int.ofNat (cs.get ⟨i2, hi2⟩).w) (Int.ofNat ((cs.get ⟨i2, hi2⟩).k + 1)) (cs.get ⟨i2, hi2⟩).P.1
      (cs.get ⟨i2, hi2⟩).s hs2 (ConjDist.den_split (g0 :: gs) (j + 1 + 1) _ _ _ hvw2) _
      (fun N => UnitPow.layer_unit_inv (g0 :: gs) _ _ _ (j + 2) hab2 N)
      B s3 d hB

end ConjList

#print axioms ConjList.CD
#print axioms ConjList.Good
#print axioms ConjList.seqOf
#print axioms ConjList.good_exists
#print axioms ConjList.list_choice
#print axioms ConjList.conj_list
