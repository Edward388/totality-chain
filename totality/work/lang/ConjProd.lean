/-
  lang/ConjProd — the level factor is the product over the chosen conjugates (LGL P2d-0, T4, K7c, MG9d-3c-3h,
  toward the roots of the layer polynomial in Tower.galois). As in lang/ConjSplit, one choice of conjugate data and
  step constants make exactly r of the n conjugates pass the root test of the level factor G_N = g1^φ ++ [1] at
  every step, the same ones. G_N has length r + 1 and top coefficient 1 (len_app1, coef_app_top), the r passing
  samples are approximate roots of G_N modulo ℓ^(cG+1), pairwise distinct up to D + 1, so lang/SplitConst gives
  at every step, coefficientwise,
      (D+1)^tri(r) · G_N = (D+1)^tri(r) · Π_(passing i) (x − s_i) + ℓ^(cG+1) · E′                  (conj_prod)
    len_app1, coef_app_top, conj_prod
  Lean 4 core plus lang/ConjSplit, lang/SplitConst; proofs by hand, no axioms.
-/
import lang.ConjSplit
import lang.SplitConst

namespace ConjProd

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
open HSplitB (lprod)
open ConjPick (dl dl_len dl_lt dl_dist)

theorem len_app1 {A : Type} (c : A) : ∀ l : List A, (l ++ [c]).length = l.length + 1
  | [] => rfl
  | _ :: l => congrArg Nat.succ (len_app1 c l)

theorem coef_app_top {R : Type} (K : CRing R) (c : R) : ∀ l : List R, coef K (l ++ [c]) l.length = c
  | [] => rfl
  | _ :: l => coef_app_top K c l

section
variable (g0 : Int) (gs : List Int) {S : Type} (K : CRing S) (Z : ZTest K)
  (φ : RHom K (qRing intR intZT (g0 :: gs))) {hS a b : List S} {m H : S} {r : Nat} (S0 : DSt K Z hS a b m H r 0)

/-- **the chosen conjugates: exactly r pass at every step, the same ones, and (D+1)^k G_N ≡ (D+1)^k Π (x − s_i) mod ℓ^(cG+1).** -/
theorem conj_prod (j : Nat) (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (p F : List Int) (e' : Nat)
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
      ∀ N, Exists fun E' : List (QT intR intZT (g0 :: gs)) => ∀ i : Nat,
        (qRing intR intZT (g0 :: gs)).mul
            (pw (qRing intR intZT (g0 :: gs)) ((iota intR intZT (g0 :: gs)).f (Int.ofNat (D + 1))) (tri r))
            (coef (qRing intR intZT (g0 :: gs)) (RootPickV.GL (g0 :: gs) K Z φ S0 cG cB N) i)
          = (qRing intR intZT (g0 :: gs)).add ((qRing intR intZT (g0 :: gs)).mul
              (pw (qRing intR intZT (g0 :: gs)) ((iota intR intZT (g0 :: gs)).f (Int.ofNat (D + 1))) (tri r))
              (coef (qRing intR intZT (g0 :: gs)) (lprod (qRing intR intZT (g0 :: gs)) Zq
                ((filt (fun i => pT (fun N => pm2 j (cG + N)) (g0 :: gs) (RootPickV.GL (g0 :: gs) K Z φ S0 cG cB N) N
                    (qred intR intZT (g0 :: gs) (mk intR intZT (ConjBoth.rsT (g0 :: gs) j Cs r0 cs i (idx cG cB N)))))
                  (dl cs.length)).map
                  (fun i => qred intR intZT (g0 :: gs) (mk intR intZT (ConjBoth.rsT (g0 :: gs) j Cs r0 cs i (idx cG cB N)))))).1 i))
            ((qRing intR intZT (g0 :: gs)).mul ((iota intR intZT (g0 :: gs)).f (Int.ofNat ((j + 2) ^ (cG + 1))))
              (coef (qRing intR intZT (g0 :: gs)) E' i)) := by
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
  refine ⟨cs, hlen, cG, cB, D, hcount, hconst, fun N => ?_⟩
  have hT : ((filt (fun i => pT (fun N => pm2 j (cG + N)) (g0 :: gs) (RootPickV.GL (g0 :: gs) K Z φ S0 cG cB N) N (qred intR intZT (g0 :: gs) (mk intR intZT (ConjBoth.rsT (g0 :: gs) j Cs r0 cs i (idx cG cB N))))) (dl cs.length)).map (fun i => qred intR intZT (g0 :: gs) (mk intR intZT (ConjBoth.rsT (g0 :: gs) j Cs r0 cs i (idx cG cB N))))).length = r := (RootPickV.len_map _ _).trans (hcount N)
  have hAP : AllPair (qRing intR intZT (g0 :: gs)) ((iota intR intZT (g0 :: gs)).f (Int.ofNat ((j + 2) ^ (cG + 1)))) ((iota intR intZT (g0 :: gs)).f (Int.ofNat (D + 1))) ((filt (fun i => pT (fun N => pm2 j (cG + N)) (g0 :: gs) (RootPickV.GL (g0 :: gs) K Z φ S0 cG cB N) N (qred intR intZT (g0 :: gs) (mk intR intZT (ConjBoth.rsT (g0 :: gs) j Cs r0 cs i (idx cG cB N))))) (dl cs.length)).map (fun i => qred intR intZT (g0 :: gs) (mk intR intZT (ConjBoth.rsT (g0 :: gs) j Cs r0 cs i (idx cG cB N))))) := by
    have h := FiltCount.allPair_filt (qRing intR intZT (g0 :: gs)) _ _ (pT (fun N => pm2 j (cG + N)) (g0 :: gs) (RootPickV.GL (g0 :: gs) K Z φ S0 cG cB N) N) _ (hlG' N)
    rw [← PickSplit.filt_map_eq] at h
    exact h
  have hAR : HSplitC.AllRoot (qRing intR intZT (g0 :: gs)) ((iota intR intZT (g0 :: gs)).f (Int.ofNat ((j + 2) ^ (cG + 1)))) (RootPickV.GL (g0 :: gs) K Z φ S0 cG cB N) ((filt (fun i => pT (fun N => pm2 j (cG + N)) (g0 :: gs) (RootPickV.GL (g0 :: gs) K Z φ S0 cG cB N) N (qred intR intZT (g0 :: gs) (mk intR intZT (ConjBoth.rsT (g0 :: gs) j Cs r0 cs i (idx cG cB N))))) (dl cs.length)).map (fun i => qred intR intZT (g0 :: gs) (mk intR intZT (ConjBoth.rsT (g0 :: gs) j Cs r0 cs i (idx cG cB N))))) := by
    have h := PickSplit.allRoot_pass (g0 :: gs) (fun N => pm2 j (cG + N)) (RootPickV.GL (g0 :: gs) K Z φ S0 cG cB N) N j (cG + 1) (RootPickF.mod_G j cG N)
      ((dl cs.length).map (fun i => qred intR intZT (g0 :: gs) (mk intR intZT (ConjBoth.rsT (g0 :: gs) j Cs r0 cs i (idx cG cB N)))))
    rw [← PickSplit.filt_map_eq] at h
    exact h
  have hlenG : (RootPickV.GL (g0 :: gs) K Z φ S0 cG cB N).length = r + 1 :=
    (len_app1 _ _).trans (congrArg Nat.succ (RootPickV.len_g1 (g0 :: gs) K Z φ S0 cG cB N))
  have htop : coef (qRing intR intZT (g0 :: gs)) (RootPickV.GL (g0 :: gs) K Z φ S0 cG cB N) r = (qRing intR intZT (g0 :: gs)).one :=
    (congrArg (coef (qRing intR intZT (g0 :: gs)) (RootPickV.GL (g0 :: gs) K Z φ S0 cG cB N)) (RootPickV.len_g1 (g0 :: gs) K Z φ S0 cG cB N).symm).trans (coef_app_top _ _ _)
  have hlenG' : (RootPickV.GL (g0 :: gs) K Z φ S0 cG cB N).length = ((filt (fun i => pT (fun N => pm2 j (cG + N)) (g0 :: gs) (RootPickV.GL (g0 :: gs) K Z φ S0 cG cB N) N (qred intR intZT (g0 :: gs) (mk intR intZT (ConjBoth.rsT (g0 :: gs) j Cs r0 cs i (idx cG cB N))))) (dl cs.length)).map (fun i => qred intR intZT (g0 :: gs) (mk intR intZT (ConjBoth.rsT (g0 :: gs) j Cs r0 cs i (idx cG cB N))))).length + 1 := by
    rw [hT]
    exact hlenG
  have htop' : coef (qRing intR intZT (g0 :: gs)) (RootPickV.GL (g0 :: gs) K Z φ S0 cG cB N) ((filt (fun i => pT (fun N => pm2 j (cG + N)) (g0 :: gs) (RootPickV.GL (g0 :: gs) K Z φ S0 cG cB N) N (qred intR intZT (g0 :: gs) (mk intR intZT (ConjBoth.rsT (g0 :: gs) j Cs r0 cs i (idx cG cB N))))) (dl cs.length)).map (fun i => qred intR intZT (g0 :: gs) (mk intR intZT (ConjBoth.rsT (g0 :: gs) j Cs r0 cs i (idx cG cB N))))).length = (qRing intR intZT (g0 :: gs)).one := by
    rw [hT]
    exact htop
  have hs := SplitConst.split_const (qRing intR intZT (g0 :: gs)) Zq ((iota intR intZT (g0 :: gs)).f (Int.ofNat ((j + 2) ^ (cG + 1)))) ((iota intR intZT (g0 :: gs)).f (Int.ofNat (D + 1))) (RootPickV.GL (g0 :: gs) K Z φ S0 cG cB N) ((filt (fun i => pT (fun N => pm2 j (cG + N)) (g0 :: gs) (RootPickV.GL (g0 :: gs) K Z φ S0 cG cB N) N (qred intR intZT (g0 :: gs) (mk intR intZT (ConjBoth.rsT (g0 :: gs) j Cs r0 cs i (idx cG cB N))))) (dl cs.length)).map (fun i => qred intR intZT (g0 :: gs) (mk intR intZT (ConjBoth.rsT (g0 :: gs) j Cs r0 cs i (idx cG cB N))))) hAP hAR hlenG' htop'
  rw [hT] at hs
  exact hs

end

end ConjProd

#print axioms ConjProd.len_app1
#print axioms ConjProd.coef_app_top
#print axioms ConjProd.conj_prod
