/-
  lang/WRootsFD — deg w pairwise distinct root sequences of the layer polynomial (LGL P2d-0, T4, K7c, MG9d-3c-3h,
  toward Tower.galois). As in lang/WRootsF.w_roots_f, with deg w = rw′ + 1 and (D+1)^tri(rw+1) = 2δ + 1 + s: the
  passing samples start root sequences staying near them (lang/WRootsCN.w_roots_cn), they are pairwise related at
  ℓ^(δ+1+s+δ) (the pair relations of the samples, lang/FiltCount.allPair_filt), and D + 1 < ℓ^(δ+1+s)
  (lang/SepBound.sep_tri); lang/DistList.dist_list then gives a list of w0.length root sequences of w, each near a
  passing sample, pairwise distinct in both orders (w_roots_fd).
    w_roots_fd
  Lean 4 core plus lang/WRootsF, lang/WRootsCN, lang/DistList, lang/SepBound; proofs by hand, no axioms.
-/
import lang.WRootsF
import lang.WRootsCN
import lang.DistList
import lang.SepBound

namespace WRootsFD


open DetChain LibRing
open LibInt (intR)
open LibPoly (ev)
open Found.Mot57 (coef)
open Found.Mot60 (ZTest PolT mk polRing)
open PolQuotZ (QT qRing qred)
open AdjRootZ (iota)
open LocDich (intZT)
open LocFirst (Mn HB)
open HSplitC (AllPair)
open HSplitD (tri)
open FiltCount (filt)
open RootFix (pT)
open RootDichM (pm2)
open MonicD (MonicD firstN)
open PairIdx (DistL)
open WPickC (GwL BqL)

/-- **the step constants exist; then every precision gives rw pairwise distinct root sequences of w.** -/
theorem w_roots_fd (j : Nat) (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (g p : List Int)
    (hI : ResField.Irr (ZMod.ring (j + 1)) (ZpField.zpField j hpr) (p.map (IntRed.rho (j + 1)).f))
    (f' : Nat) (hφ : MonicD intR (p ++ [intR.one]) (f' + 1)) (e' : Nat) (hdeg : (e' + 1) * (f' + 1) ≤ g.length)
    (F U V W : QT intR intZT g)
    (hG : (qRing intR intZT g).add (pw (qRing intR intZT g) (qred intR intZT g (mk intR intZT (p ++ [intR.one]))) (e' + 1))
      ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (j + 1 + 1))) F) = (qRing intR intZT g).zero)
    (hB : (qRing intR intZT g).add ((qRing intR intZT g).mul F U) ((qRing intR intZT g).mul (qred intR intZT g (mk intR intZT (p ++ [intR.one]))) V)
      = (qRing intR intZT g).add (qRing intR intZT g).one ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (j + 1 + 1))) W))
    (hg : 1 ≤ g.length) (Zq : ZTest (qRing intR intZT g))
    (H : List Int) (rw dq δ D : Nat) (rw' : Nat) (hrw : rw = rw' + 1)
    (hbig : Exists fun t : Nat => (D + 1) ^ tri (rw + 1) = δ + δ + 1 + t)
    (r : Nat → Nat → List Int) (nc : Nat) (hn : 0 < nc)
    (hr : ∀ i, i < nc → AlgClos.RootSeq (j + 2) H (g ++ [intR.one]) (r i))
    (ix : List Nat) (hix : ∀ i, i ∈ ix → i < nc) (hd : DistL ix)
    (hrel : ∀ i i2, i ∈ ix → i2 ∈ ix → (i = i2 → False) → ∀ N, Exists fun b : QT intR intZT g =>
      Exists fun E : QT intR intZT g =>
      (qRing intR intZT g).mul b ((qRing intR intZT g).add (qred intR intZT g (mk intR intZT (r i N))) ((qRing intR intZT g).neg (qred intR intZT g (mk intR intZT (r i2 N)))))
        = (qRing intR intZT g).add ((iota intR intZT g).f (Int.ofNat (D + 1))) ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat ((j + 2) ^ N))) E))
    (hab : rw + dq = ix.length)
    (hp : ∀ d, d ∣ (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (wd : Nat) (hnd : FTAChain.Dv (j + 1 + 1) wd → False)
    (A B E : List Int) (hBH : HB j δ wd H A B E) (hm : MonicD intR H (dq + rw)) :
    Exists fun s : Nat => (D + 1) ^ tri (rw + 1) = δ + δ + 1 + s ∧
      Exists fun cG : Nat => Exists fun cB : Nat => ∀ n c a : Nat,
      δ + δ + 1 + n = cG + 0 + 1 + (cB + 0 + 1) + c → ∀ (w0 : List Int) (b e1 : PolT intR intZT), w0.length = rw →
      mk intR intZT H = (polRing intR intZT).add ((polRing intR intZT).mul (mk intR intZT (w0 ++ [intR.one])) b)
        ((polRing intR intZT).mul (mk intR intZT [Mn j δ n]) e1) →
      Exists fun rs : List (Nat → List Int) => rs.length = w0.length ∧
        DistList.All (fun r' => AlgClos.RootSeq (j + 1 + 1) (w0 ++ [intR.one]) (g ++ [intR.one]) r' ∧
          Exists fun x => x ∈ filt (pT (fun _ => pm2 j (cG + 0)) g (GwL g w0) 0) (ix.map fun i => qred intR intZT g (mk intR intZT (r i (cG + 0 + 1 + (cB + 0 + 1) + a)))) ∧
            DistList.Near g j δ s r' x) rs ∧
        DistList.PairD (j + 1 + 1) (g ++ [intR.one]) rs := by
  obtain ⟨s, hs⟩ := hbig
  refine ⟨s, hs, ?_⟩
  obtain ⟨cG, hcG⟩ := HSplitE.pow_form D (tri (rw + 1))
  obtain ⟨cB, hcB⟩ := HSplitE.pow_form D (tri (dq + 1))
  refine ⟨cG, cB, fun n c a hK w0 b e1 hw0 hH => ?_⟩
  have hlen : (GwL g w0).length = rw + 1 := (WPickC.len_GwL g w0).trans (congrArg Nat.succ hw0)
  have hlenB : (BqL g H w0 dq).length = dq + 1 := WPickC.len_BqL g H w0 dq
  obtain ⟨A1, B1, E1, hBw⟩ := WBez.w_bez j δ wd n H (w0 ++ [intR.one]) A B E b e1 hH hBH
  have hRs : (D + 1) ^ tri (GwL g w0).length = δ + δ + 1 + s := by
    rw [hlen]
    exact hs
  have hm' : MonicD intR H (dq + w0.length) := by
    rw [hw0]
    exact hm
  have hab' : w0.length + dq = (ix.map fun i => qred intR intZT g (mk intR intZT (r i (cG + 0 + 1 + (cB + 0 + 1) + a)))).length := by
    rw [hw0, WCof.len_map]
    exact hab
  have hcP : Exists fun t : Nat => pm2 j (cG + 0) + 1 + 1 = (j + 2) ^ ((D + 1) ^ tri (GwL g w0).length) * t := by
    rw [hlen, hcG]
    exact RootPickF.mod_G j cG 0
  have hcQ : Exists fun t : Nat => pm2 j (cB + 0) + 1 + 1 = (j + 2) ^ ((D + 1) ^ tri (BqL g H w0 dq).length) * t := by
    rw [hlenB, hcB]
    exact RootPickF.mod_G j cB 0
  have hk : cG + 0 + 1 + (cB + 0 + 1) + a = cG + 1 + (cB + 1 + a) := by lib_nat
  have hk2 : cG + 0 + 1 + (cB + 0 + 1) + a = cB + 1 + (cG + 1 + a) := by lib_nat
  have hlG : AllPair (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat ((j + 2) ^ ((D + 1) ^ tri (GwL g w0).length))))
      ((iota intR intZT g).f (Int.ofNat (D + 1))) (ix.map fun i => qred intR intZT g (mk intR intZT (r i (cG + 0 + 1 + (cB + 0 + 1) + a)))) := by
    rw [hlen, hcG, hk]
    exact RootPickF.pair_G g j D (cG + 1) (cB + 1 + a) (fun i N => qred intR intZT g (mk intR intZT (r i N))) ix hd hrel
  have hlB : AllPair (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat ((j + 2) ^ ((D + 1) ^ tri (BqL g H w0 dq).length))))
      ((iota intR intZT g).f (Int.ofNat (D + 1))) (ix.map fun i => qred intR intZT g (mk intR intZT (r i (cG + 0 + 1 + (cB + 0 + 1) + a)))) := by
    rw [hlenB, hcB, hk2]
    exact RootPickF.pair_G g j D (cB + 1) (cG + 1 + a) (fun i N => qred intR intZT g (mk intR intZT (r i N))) ix hd hrel
  have h := WRootsCN.w_roots_cn j hpr g p hI f' hφ e' hdeg F U V W hG hB hg Zq D cG cB a c H w0 b e1 δ n dq hK hH hm'
    r nc hn hr ix hix hab' hcP hcQ hlG hlB hp wd hnd A1 B1 E1 hBw s hRs
  have hexp : (D + 1) ^ tri (GwL g w0).length = δ + 1 + s + δ := hRs.trans (by lib_nat)
  have hP : AllPair (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat ((j + 1 + 1) ^ (δ + 1 + s + δ)))) ((iota intR intZT g).f (Int.ofNat (D + 1)))
      (filt (pT (fun _ => pm2 j (cG + 0)) g (GwL g w0) 0) (ix.map fun i => qred intR intZT g (mk intR intZT (r i (cG + 0 + 1 + (cB + 0 + 1) + a))))) := by
    have hf := FiltCount.allPair_filt (qRing intR intZT g) _ _ (pT (fun _ => pm2 j (cG + 0)) g (GwL g w0) 0) _ hlG
    rw [hexp] at hf
    exact hf
  have hs2 : (D + 1) ^ tri (rw' + 1 + 1) = δ + δ + 1 + s := by
    rw [← hrw]
    exact hs
  obtain ⟨rs, hl, hA, hD⟩ := DistList.dist_list g hg j δ s D (w0 ++ [intR.one]) (SepBound.sep_tri j D δ rw' s hs2)
    (filt (pT (fun _ => pm2 j (cG + 0)) g (GwL g w0) 0) (ix.map fun i => qred intR intZT g (mk intR intZT (r i (cG + 0 + 1 + (cB + 0 + 1) + a))))) hP
    (fun x hx => (FiltCount.mem_filt _ x _ hx).elim fun hm hpt => (h.2 x hm hpt).elim fun r' hr' => ⟨r', hr'.1, hr'.2.2⟩)
  exact ⟨rs, hl.trans h.1, hA, hD⟩

end WRootsFD

#print axioms WRootsFD.w_roots_fd
