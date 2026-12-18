/-
  lang/ConjSplit — the level factor splits along the chosen conjugates (LGL P2d-0, T4, K7c, MG9d-3c-3h, toward the
  roots of the layer polynomial in Tower.galois). As in lang/ConjPick.conj_pick, one choice of conjugate data and
  step constants cG + 1 = (D+1)^tri(r+1), cB + 1 = (D+1)^tri(d+1) make exactly r of the n conjugates pass the
  root test of the level factor at every step, the same ones; in addition, at every step N, lang/PickSplit.split_pass
  gives
      (D+1)^k · G_N = Π_(passing i) (x − s_i) · Q + ℓ^(cG+1) · E
  in the layer (conj_split).
    conj_split
  Lean 4 core plus lang/ConjPick, lang/PickSplit; proofs by hand, no axioms.
-/
import lang.ConjPick
import lang.PickSplit

namespace ConjSplit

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
open HSplitC (AllPair)
open HSplitD (tri)
open HSplitB (Split)
open ConjPick (dl dl_len dl_lt dl_dist)

section
variable (g0 : Int) (gs : List Int) {S : Type} (K : CRing S) (Z : ZTest K)
  (φ : RHom K (qRing intR intZT (g0 :: gs))) {hS a b : List S} {m H : S} {r : Nat} (S0 : DSt K Z hS a b m H r 0)

/-- **the chosen conjugates: exactly r pass at every step, the same ones, and the level factor splits along them.** -/
theorem conj_split (j : Nat) (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (p F : List Int) (e' : Nat)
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
      Exists fun D : Nat =>
      (∀ N, (filt (fun i => pT (fun N => pm2 j (cG + N)) (g0 :: gs) (RootPickV.GL (g0 :: gs) K Z φ S0 cG cB N) N
          (qred intR intZT (g0 :: gs) (mk intR intZT (ConjBoth.rsT (g0 :: gs) j Cs r0 cs i (idx cG cB N)))))
          (dl cs.length)).length = r) ∧
      (∀ N i, i ∈ dl cs.length → pT (fun N => pm2 j (cG + N)) (g0 :: gs) (RootPickV.GL (g0 :: gs) K Z φ S0 cG cB N) N
            (qred intR intZT (g0 :: gs) (mk intR intZT (ConjBoth.rsT (g0 :: gs) j Cs r0 cs i (idx cG cB N))))
          = pT (fun N => pm2 j (cG + N)) (g0 :: gs) (RootPickV.GL (g0 :: gs) K Z φ S0 cG cB 0) 0
            (qred intR intZT (g0 :: gs) (mk intR intZT (ConjBoth.rsT (g0 :: gs) j Cs r0 cs i (idx cG cB 0))))) ∧
      ∀ N, Exists fun k : Nat => Split (qRing intR intZT (g0 :: gs)) Zq
        ((iota intR intZT (g0 :: gs)).f (Int.ofNat ((j + 2) ^ (cG + 1))))
        (pw (qRing intR intZT (g0 :: gs)) ((iota intR intZT (g0 :: gs)).f (Int.ofNat (D + 1))) k)
        (RootPickV.GL (g0 :: gs) K Z φ S0 cG cB N)
        ((filt (fun i => pT (fun N => pm2 j (cG + N)) (g0 :: gs) (RootPickV.GL (g0 :: gs) K Z φ S0 cG cB N) N
            (qred intR intZT (g0 :: gs) (mk intR intZT (ConjBoth.rsT (g0 :: gs) j Cs r0 cs i (idx cG cB N)))))
          (dl cs.length)).map
          (fun i => qred intR intZT (g0 :: gs) (mk intR intZT (ConjBoth.rsT (g0 :: gs) j Cs r0 cs i (idx cG cB N))))) := by
  obtain ⟨cs, hlen, hroot, D, hD⟩ := ConjBoth.conj_total j hpr g0 gs p F e' hI hGm hF h hIq r0 hr0 C0 Cs as has hne
  have hab' : r + d = (dl cs.length).length := by
    rw [dl_len, hlen]
    exact hab
  obtain ⟨cG, hcG⟩ := HSplitE.pow_form D (tri (r + 1))
  obtain ⟨cB, hcB⟩ := HSplitE.pow_form D (tri (d + 1))
  have hrel : ∀ i i2, i ∈ dl cs.length → i2 ∈ dl cs.length → (i = i2 → False) → ∀ N,
      Exists fun b : QT intR intZT (g0 :: gs) => Exists fun E : QT intR intZT (g0 :: gs) =>
      (qRing intR intZT (g0 :: gs)).mul b ((qRing intR intZT (g0 :: gs)).add
          (qred intR intZT (g0 :: gs) (mk intR intZT (ConjBoth.rsT (g0 :: gs) j Cs r0 cs i N)))
          ((qRing intR intZT (g0 :: gs)).neg (qred intR intZT (g0 :: gs) (mk intR intZT (ConjBoth.rsT (g0 :: gs) j Cs r0 cs i2 N)))))
        = (qRing intR intZT (g0 :: gs)).add ((iota intR intZT (g0 :: gs)).f (Int.ofNat (D + 1)))
          ((qRing intR intZT (g0 :: gs)).mul ((iota intR intZT (g0 :: gs)).f (Int.ofNat ((j + 2) ^ N))) E) :=
    fun i i2 hi hi2 hne N => hD i i2 (dl_lt cs.length i hi) (dl_lt cs.length i2 hi2) hne N
  have hcP : ∀ K, Exists fun c : Nat => pm2 j (cG + K) + 1 + 1 = (j + 2) ^ ((D + 1) ^ tri (r + 1)) * c := by
    rw [hcG]
    exact RootPickF.mod_G j cG
  have hcQ : ∀ K, Exists fun c : Nat => pm2 j (cB + K) + 1 + 1 = (j + 2) ^ ((D + 1) ^ tri (d + 1)) * c := by
    rw [hcB]
    exact RootPickF.mod_G j cB
  have hlG' : ∀ N, AllPair (qRing intR intZT (g0 :: gs))
      ((iota intR intZT (g0 :: gs)).f (Int.ofNat ((j + 2) ^ (cG + 1))))
      ((iota intR intZT (g0 :: gs)).f (Int.ofNat (D + 1)))
      ((dl cs.length).map fun i => qred intR intZT (g0 :: gs) (mk intR intZT (ConjBoth.rsT (g0 :: gs) j Cs r0 cs i (idx cG cB N))))
    := fun N => by
      rw [← RootPickF.idx_G cG cB N]
      exact RootPickF.pair_G (g0 :: gs) j D (cG + 1) (N + (cB + N + 1) + 1)
        (fun i N => qred intR intZT (g0 :: gs) (mk intR intZT (ConjBoth.rsT (g0 :: gs) j Cs r0 cs i N)))
        (dl cs.length) (dl_dist cs.length) hrel
  have hlG : ∀ N, AllPair (qRing intR intZT (g0 :: gs))
      ((iota intR intZT (g0 :: gs)).f (Int.ofNat ((j + 2) ^ ((D + 1) ^ tri (r + 1)))))
      ((iota intR intZT (g0 :: gs)).f (Int.ofNat (D + 1)))
      ((dl cs.length).map fun i => qred intR intZT (g0 :: gs) (mk intR intZT (ConjBoth.rsT (g0 :: gs) j Cs r0 cs i (idx cG cB N))))
    := fun N => by
      rw [hcG]
      exact hlG' N
  have hlB : ∀ N, AllPair (qRing intR intZT (g0 :: gs))
      ((iota intR intZT (g0 :: gs)).f (Int.ofNat ((j + 2) ^ ((D + 1) ^ tri (d + 1)))))
      ((iota intR intZT (g0 :: gs)).f (Int.ofNat (D + 1)))
      ((dl cs.length).map fun i => qred intR intZT (g0 :: gs) (mk intR intZT (ConjBoth.rsT (g0 :: gs) j Cs r0 cs i (idx cG cB N))))
    := fun N => by
      rw [hcB, ← RootPickF.idx_B cG cB N]
      exact RootPickF.pair_G (g0 :: gs) j D (cB + 1) (cG + N + 1 + N + 1)
        (fun i N => qred intR intZT (g0 :: gs) (mk intR intZT (ConjBoth.rsT (g0 :: gs) j Cs r0 cs i N)))
        (dl cs.length) (dl_dist cs.length) hrel
  obtain ⟨hcount, hconst⟩ := RootPickV.pick_level (g0 :: gs) K Z φ S0 cG cB hw Zq j hpr p hI f' hφ' e' hdeg FL U V W hG hB
    (rv (C0 :: Cs) ++ [intR.one]) hH hm hmap d hmon (ConjBoth.rsT (g0 :: gs) j Cs r0 cs) (dl cs.length)
    (fun i hi => hroot i (dl_lt cs.length i hi)) hab' j D hcP hcQ hlG hlB
  exact ⟨cs, hlen, cG, cB, D, hcount, hconst, fun N => PickSplit.split_pass (g0 :: gs) Zq (fun N => pm2 j (cG + N))
    (RootPickV.GL (g0 :: gs) K Z φ S0 cG cB N) N j (cG + 1) (RootPickF.mod_G j cG N)
    ((iota intR intZT (g0 :: gs)).f (Int.ofNat (D + 1)))
    (fun i => qred intR intZT (g0 :: gs) (mk intR intZT (ConjBoth.rsT (g0 :: gs) j Cs r0 cs i (idx cG cB N))))
    (dl cs.length) (hlG' N)⟩

end

end ConjSplit

#print axioms ConjSplit.conj_split
