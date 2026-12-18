/-
  lang/ConjPick — the consistent choice of roots of a level factor among the conjugate root sequences (LGL P2d-0,
  T4, K7c, MG9d-3c-3h, toward the roots of the layer polynomial in Tower.galois). The index list
  dl n = [n − 1, …, 0] has length n, its members are below n and it has no repetition (dl_len, dl_lt, dl_dist). For
  the n pairwise distinct roots of a monic integer polynomial h′ = rv (C0 :: Cs) ++ [1] in the number field, one
  choice of conjugate data gives total root sequences over the Dedekind layer and pair relations with one constant
  (lang/ConjBoth.conj_total); with Hensel states of h′ (first factor of degree r, cofactor of degree d, r + d = n)
  lang/RootPickF.pick_final then gives step constants for which exactly r of the n conjugates pass the root test
  of the level factor at every step, and the same ones at every step (conj_pick).
    dl, dl_len, dl_lt, dl_dist, conj_pick
  Lean 4 core plus lang/ConjBoth, lang/RootPickF; proofs by hand, no axioms.
-/
import lang.ConjBoth
import lang.RootPickF

namespace ConjPick

open DetChain LibRing HomVal
open LibInt (intR)
open LibRat (Q ratR)
open LibPoly (ev)
open Found.Mot55 (RHom)
open Found.Mot57 (coef Ext)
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
open HenselDegSeq (DSt)
open MonicD (MonicD)
open RootDichM (pm2)
open RootSeqQ (idx)
open RootFix (pT)
open PairIdx (DistL)

/-- the indices n − 1, …, 0. -/
def dl : Nat → List Nat
  | 0 => []
  | n + 1 => n :: dl n

theorem dl_len : ∀ n, (dl n).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (dl_len n)

theorem dl_lt : ∀ n i, i ∈ dl n → i < n
  | 0, _, h => nomatch h
  | n + 1, i, h => by
    have h2 : i ∈ n :: dl n := h
    cases h2 with
    | head => exact Nat.lt_succ_self n
    | tail _ h' => exact Nat.lt_succ_of_lt (dl_lt n i h')

theorem dl_dist : ∀ n, DistL (dl n)
  | 0 => True.intro
  | n + 1 => And.intro (fun h => Nat.lt_irrefl n (dl_lt n n h)) (dl_dist n)

section
variable (g0 : Int) (gs : List Int) {S : Type} (K : CRing S) (Z : ZTest K)
  (φ : RHom K (qRing intR intZT (g0 :: gs))) {hS a b : List S} {m H : S} {r : Nat} (S0 : DSt K Z hS a b m H r 0)

/-- **among the n conjugate root sequences, exactly r pass the root test of the level factor at every step, the same ones.** -/
theorem conj_pick (j : Nat) (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (p F : List Int) (e' : Nat)
    (hI : ResField.Irr (ZMod.ring (j + 1)) (ZpField.zpField j hpr) (p.map (IntRed.rho (j + 1)).f))
    (hGm : Gm intR intZT (g0 :: gs) = (polRing intR intZT).add
      (pw (polRing intR intZT) (mk intR intZT (p ++ [intR.one])) (e' + 1))
      ((polRing intR intZT).mul (mk intR intZT [Int.ofNat (j + 1 + 1)]) (mk intR intZT F)))
    (hF : LayerM.inM j (g0 :: gs) p (qred intR intZT (g0 :: gs) (mk intR intZT F)) = false)
    (h : List Int) (hIq : ResField.Irr ratR ratFT (h.map castH.f))
    (r0 : Nat → List Int) (hr0 : AlgClos.RootSeq (j + 2) (h ++ [intR.one]) ((g0 :: gs) ++ [intR.one]) r0)
    (C0 : Int) (Cs : List Int) (as : List (QT ratR ratFT.Z (h.map castH.f)))
    (has : ∀ i : Nat, ∀ hi : i < as.length, ev (qRing ratR ratFT.Z (h.map castH.f))
      (rv (((C0 :: Cs).map (iota intR intZT h).f).map (quotMapH intR intZT ratR ratFT.Z castH h).f)
        ++ [(qRing ratR ratFT.Z (h.map castH.f)).one]) (as.get ⟨i, hi⟩) = (qRing ratR ratFT.Z (h.map castH.f)).zero)
    (hne : ∀ i i2 : Nat, ∀ hi : i < as.length, ∀ hi2 : i2 < as.length, (i = i2 → False) →
      (QuotZT.qTestZ ratR ratFT.Z (h.map castH.f)).isZ ((qRing ratR ratFT.Z (h.map castH.f)).add (as.get ⟨i, hi⟩)
        ((qRing ratR ratFT.Z (h.map castH.f)).neg (as.get ⟨i2, hi2⟩))) = false)
    (hw : 1 ≤ (g0 :: gs).length) (Zq : ZTest (qRing intR intZT (g0 :: gs)))
    (f' : Nat) (hφ' : MonicD intR (p ++ [intR.one]) (f' + 1)) (hdeg : (e' + 1) * (f' + 1) ≤ (g0 :: gs).length)
    (FL U V W : QT intR intZT (g0 :: gs))
    (hG : (qRing intR intZT (g0 :: gs)).add
      (pw (qRing intR intZT (g0 :: gs)) (qred intR intZT (g0 :: gs) (mk intR intZT (p ++ [intR.one]))) (e' + 1))
      ((qRing intR intZT (g0 :: gs)).mul ((iota intR intZT (g0 :: gs)).f (Int.ofNat (j + 1 + 1))) FL)
        = (qRing intR intZT (g0 :: gs)).zero)
    (hB : (qRing intR intZT (g0 :: gs)).add ((qRing intR intZT (g0 :: gs)).mul FL U)
      ((qRing intR intZT (g0 :: gs)).mul (qred intR intZT (g0 :: gs) (mk intR intZT (p ++ [intR.one]))) V)
      = (qRing intR intZT (g0 :: gs)).add (qRing intR intZT (g0 :: gs)).one
        ((qRing intR intZT (g0 :: gs)).mul ((iota intR intZT (g0 :: gs)).f (Int.ofNat (j + 1 + 1))) W))
    (hH : φ.f H = (qRing intR intZT (g0 :: gs)).zero)
    (hm : φ.f m = (iota intR intZT (g0 :: gs)).f (Int.ofNat (j + 1 + 1)))
    (hmap : Ext (qRing intR intZT (g0 :: gs)) (hS.map φ.f) ((rv (C0 :: Cs) ++ [intR.one]).map (iota intR intZT (g0 :: gs)).f))
    (d : Nat) (hmon : MonicD (qRing intR intZT (g0 :: gs)) (hS.map φ.f) (d + r)) (hab : r + d = as.length) :
    Exists fun cs : List (CD h) => cs.length = as.length ∧ Exists fun cG : Nat => Exists fun cB : Nat =>
      (∀ N, (filt (fun i => pT (fun N => pm2 j (cG + N)) (g0 :: gs) (RootPickV.GL (g0 :: gs) K Z φ S0 cG cB N) N
          (qred intR intZT (g0 :: gs) (mk intR intZT (ConjBoth.rsT (g0 :: gs) j Cs r0 cs i (idx cG cB N)))))
          (dl cs.length)).length = r) ∧
        ∀ N i, i ∈ dl cs.length → pT (fun N => pm2 j (cG + N)) (g0 :: gs) (RootPickV.GL (g0 :: gs) K Z φ S0 cG cB N) N
            (qred intR intZT (g0 :: gs) (mk intR intZT (ConjBoth.rsT (g0 :: gs) j Cs r0 cs i (idx cG cB N))))
          = pT (fun N => pm2 j (cG + N)) (g0 :: gs) (RootPickV.GL (g0 :: gs) K Z φ S0 cG cB 0) 0
            (qred intR intZT (g0 :: gs) (mk intR intZT (ConjBoth.rsT (g0 :: gs) j Cs r0 cs i (idx cG cB 0)))) := by
  obtain ⟨cs, hlen, hroot, D, hD⟩ := ConjBoth.conj_total j hpr g0 gs p F e' hI hGm hF h hIq r0 hr0 C0 Cs as has hne
  have hab' : r + d = (dl cs.length).length := by
    rw [dl_len, hlen]
    exact hab
  exact ⟨cs, hlen, RootPickF.pick_final (g0 :: gs) K Z φ S0 hw Zq j hpr p hI f' hφ' e' hdeg FL U V W hG hB
    (rv (C0 :: Cs) ++ [intR.one]) hH hm hmap d hmon (ConjBoth.rsT (g0 :: gs) j Cs r0 cs) (dl cs.length)
    (fun i hi => hroot i (dl_lt cs.length i hi)) hab' D (dl_dist cs.length)
    (fun i i2 hi hi2 hne N => hD i i2 (dl_lt cs.length i hi) (dl_lt cs.length i2 hi2) hne N)⟩

end

end ConjPick

#print axioms ConjPick.dl
#print axioms ConjPick.dl_len
#print axioms ConjPick.dl_lt
#print axioms ConjPick.dl_dist
#print axioms ConjPick.conj_pick
