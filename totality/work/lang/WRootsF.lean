/-
  lang/WRootsF — the root sequences of the layer polynomial from the conjugates, with the step constants chosen
  (LGL P2d-0, T4, K7c, MG9d-3c-3h, toward Tower.galois). As in lang/RootPickF.pick_final, choose
  cG + 1 = (D+1)^tri(deg w + 1) and cB + 1 = (D+1)^tri(dq + 1) (lang/HSplitE.pow_form). Then for every precision n
  of the local factorization H = w b + M_n e′ with 2δ + 1 + n = (cG + 1) + (cB + 1) + c and deg w = rw, the moduli
  (RootPickF.mod_G), the pair hypotheses at the sample precision (RootPickF.pair_G from pair relations of the
  conjugate root sequences), the Bézout identity of w (lang/WBez.w_bez) and the root bound (lang/WBez.root_bound,
  when (D+1)^tri(rw+1) ≥ 2δ + 1) are supplied, and lang/WRootsC.w_roots_c gives: exactly rw of the rw + dq
  conjugate samples pass, and each passing sample starts a root sequence of w (w_roots_f).
    w_roots_f
  Lean 4 core plus lang/WRootsC, lang/WBez, lang/RootPickF, lib/Semi (lib_nat); proofs by hand, no axioms.
-/
import lang.WRootsC
import lang.WBez
import lang.RootPickF
import lib.Semi

namespace WRootsF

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

/-- **the step constants exist; then every precision gives rw picked samples starting root sequences of w.** -/
theorem w_roots_f (j : Nat) (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (g p : List Int)
    (hI : ResField.Irr (ZMod.ring (j + 1)) (ZpField.zpField j hpr) (p.map (IntRed.rho (j + 1)).f))
    (f' : Nat) (hφ : MonicD intR (p ++ [intR.one]) (f' + 1)) (e' : Nat) (hdeg : (e' + 1) * (f' + 1) ≤ g.length)
    (F U V W : QT intR intZT g)
    (hG : (qRing intR intZT g).add (pw (qRing intR intZT g) (qred intR intZT g (mk intR intZT (p ++ [intR.one]))) (e' + 1))
      ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (j + 1 + 1))) F) = (qRing intR intZT g).zero)
    (hB : (qRing intR intZT g).add ((qRing intR intZT g).mul F U) ((qRing intR intZT g).mul (qred intR intZT g (mk intR intZT (p ++ [intR.one]))) V)
      = (qRing intR intZT g).add (qRing intR intZT g).one ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (j + 1 + 1))) W))
    (hg : 1 ≤ g.length) (Zq : ZTest (qRing intR intZT g))
    (H : List Int) (rw dq δ D : Nat) (hbig : Exists fun t : Nat => (D + 1) ^ tri (rw + 1) = δ + δ + 1 + t)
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
    Exists fun cG : Nat => Exists fun cB : Nat => ∀ n c a : Nat,
      δ + δ + 1 + n = cG + 0 + 1 + (cB + 0 + 1) + c → ∀ (w0 : List Int) (b e1 : PolT intR intZT), w0.length = rw →
      mk intR intZT H = (polRing intR intZT).add ((polRing intR intZT).mul (mk intR intZT (w0 ++ [intR.one])) b)
        ((polRing intR intZT).mul (mk intR intZT [Mn j δ n]) e1) →
      (filt (pT (fun _ => pm2 j (cG + 0)) g (GwL g w0) 0) (ix.map fun i => qred intR intZT g (mk intR intZT (r i (cG + 0 + 1 + (cB + 0 + 1) + a))))).length = w0.length ∧
        ∀ x, x ∈ (ix.map fun i => qred intR intZT g (mk intR intZT (r i (cG + 0 + 1 + (cB + 0 + 1) + a)))) → pT (fun _ => pm2 j (cG + 0)) g (GwL g w0) 0 x = true →
          Exists fun r' : Nat → List Int =>
            AlgClos.RootSeq (j + 1 + 1) (w0 ++ [intR.one]) (g ++ [intR.one]) r' ∧ r' 0 = x.1.1 := by
  obtain ⟨cG, hcG⟩ := HSplitE.pow_form D (tri (rw + 1))
  obtain ⟨cB, hcB⟩ := HSplitE.pow_form D (tri (dq + 1))
  refine ⟨cG, cB, fun n c a hK w0 b e1 hw0 hH => ?_⟩
  have hlen : (GwL g w0).length = rw + 1 := (WPickC.len_GwL g w0).trans (congrArg Nat.succ hw0)
  have hlenB : (BqL g H w0 dq).length = dq + 1 := WPickC.len_BqL g H w0 dq
  obtain ⟨A1, B1, E1, hBw⟩ := WBez.w_bez j δ wd n H (w0 ++ [intR.one]) A B E b e1 hH hBH
  have hR : Exists fun t : Nat => (j + 2) ^ ((D + 1) ^ tri (GwL g w0).length) = (j + 1 + 1) ^ (δ + δ + 1) * t := by
    rw [hlen]
    obtain ⟨t, ht⟩ := hbig
    exact WBez.root_bound (j + 2) δ _ t ht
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
  exact WRootsC.w_roots_c j hpr g p hI f' hφ e' hdeg F U V W hG hB hg Zq D cG cB a c H w0 b e1 δ n dq hK hH hm'
    r nc hn hr ix hix hab' hcP hcQ hlG hlB hp wd hnd A1 B1 E1 hBw hR

end WRootsF

#print axioms WRootsF.w_roots_f
