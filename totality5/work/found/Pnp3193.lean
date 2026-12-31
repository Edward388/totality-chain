/-
  T330 piece 3193. found/Pnp3193 -- chain 3, step C3-7 s4 (TLA9f-18a, route R2): value bounds of the seed-field sum,
  one and zero. The reduction trimT (remT (trimT l) ng p d) satisfies the value bound whenever l does and has entries
  at most q and length at most N (vb_qred: trimming keeps the bounds, the remainder has entries at most q and length
  at most D). The sum qaddT a b ng p d reduces mapMT (addRT a b) p (vb_addLT of Pnp3186; vb_qaddT), the one reduces the
  list [md (q+1) 1] (vb_qoneT) and the zero is the trimmed remainder of [] (vb_qzeroT).
    * vb_qred, vb_qaddT, vb_qoneT, vb_qzeroT.
  CIC dependence: none.
-/
import found.Pnp3190
import found.Pnp3141
namespace Found.Pnp3193
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp3001 (VB)
open Found.Pnp3002 (nb)
open Found.Pnp3005 (allB cL allB_mono)
open Found.Pnp3006 (cP)
open Found.Pnp3053 (modT cnt cnt_md)
open Found.Pnp3055 (mapMT den_mapMT mapMod_md mapMd den_modC)
open Found.Pnp3124 (remT den_remT)
open Found.Pnp3134 (addRT den_addRT)
open Found.Pnp3136 (trimT den_trimT)
open Found.Pnp3141 (qaddT qoneT qzeroT)
open Found.Pnp3159 (le3 vb_modT)
open Found.Pnp3169 (allB_remF len_remF allB_mapMd len_mapMd)
open Found.Pnp3171 (cS)
open Found.Pnp3172 (vb_remT)
open Found.Pnp3177 (vb_trimT allB_trimN len_trimN)
open Found.Pnp3179 (cPP allB_addRS len_addRS)
open Found.Pnp3186 (vb_addLT)
open LibMod (md)

section
variable {G : List Ty}

/-- **the value bound of the reduction step.** -/
theorem vb_qred (q M N W D : Nat) (h8 : 8 <= W) (h3 : 3 * (6 * M + 2) + 2 <= W)
    (hW : cL M N + cL M N + 2 + (6 * M + 2) <= W) (hP : cP M N <= W) (hS : cS M N <= W)
    (hAA : q + q * q <= M) (hq2 : q + q <= M) (hq1 : Nat.lt (q + 1) M) (h1 : 1 <= D) (hDN : D + 1 <= N)
    (l ng : Tm G (.list .nat)) (p d : Tm G .nat) (r : Env G)
    (hl : VB W l r) (hng : VB W ng r) (hpv : VB W p r) (hdv : VB W d r)
    (hp : den p r = q + 1) (hD : den d r = D)
    (hlB : allB q (den l r)) (hlN : (den l r).length <= N) (hgB : allB q (den ng r)) (hgN : (den ng r).length <= N) :
    VB W (trimT (remT (trimT l) ng p d)) r := by
  have hM : 6 * M + 2 <= W := le3 (6 * M + 2) W h3
  have hqM : q <= M := Nat.le_trans (Nat.le_add_right q q) hq2
  have hL : cL M N <= W := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
    (Nat.le_trans (Nat.le_add_right _ _) hW))
  have vT1 := vb_trimT M N W hM h8 hL l r hl (allB_mono q M hqM _ hlB) hlN
  have eT1 := den_trimT l r
  have hT1B : allB q (den (trimT l) r) := Eq.mpr (congrArg (allB q) eT1) (allB_trimN q _ hlB)
  have hT1N : (den (trimT l) r).length <= N := Eq.mpr (congrArg (fun l : List Nat => l.length <= N) eT1)
    (Nat.le_trans (len_trimN _) hlN)
  have vR := vb_remT q M N W D h8 h3 hW hP hS hAA hq2 hq1 h1 hDN (trimT l) ng p d r vT1 hng hpv hdv hp hD hT1B hT1N hgB hgN
  have eR : den (remT (trimT l) ng p d) r = Found.Pnp3120.remF q (den ng r) D (den (trimT l) r) := by
    rw [den_remT q _ ng p d r hp, hD]
  have hRB : allB M (den (remT (trimT l) ng p d) r) := Eq.mpr (congrArg (allB M) eR) (allB_mono q M hqM _ (allB_remF q _ D _))
  have hRN : (den (remT (trimT l) ng p d) r).length <= N := Eq.mpr (congrArg (fun l : List Nat => l.length <= N) eR)
    (Nat.le_trans (len_remF q _ D h1 _) (Nat.le_trans (Nat.le_succ D) hDN))
  exact vb_trimT M N W hM h8 hL _ r vR hRB hRN

/-- **the value bound of the seed-field sum.** -/
theorem vb_qaddT (q M N W D : Nat) (h8 : 8 <= W) (h3 : 3 * (6 * M + 2) + 2 <= W)
    (hW : cL M N + cL M N + 2 + (6 * M + 2) <= W) (hP : cP M N <= W) (hPP : cPP M N <= W) (hS : cS M N <= W)
    (hAA : q + q * q <= M) (hq2 : q + q <= M) (hq1 : Nat.lt (q + 1) M) (h1 : 1 <= D) (hDN : D + 1 <= N)
    (a b ng : Tm G (.list .nat)) (p d : Tm G .nat) (r : Env G)
    (ha : VB W a r) (hb : VB W b r) (hng : VB W ng r) (hpv : VB W p r) (hdv : VB W d r)
    (hp : den p r = q + 1) (hD : den d r = D)
    (haB : allB q (den a r)) (haN : (den a r).length <= N) (hbB : allB q (den b r)) (hbN : (den b r).length <= N)
    (hgB : allB q (den ng r)) (hgN : (den ng r).length <= N) :
    VB W (qaddT a b ng p d) r := by
  have vA : VB W (mapMT (addRT a b) p) r := vb_addLT q M N W h8 h3 hW hPP hq2 hq1 a b p r ha hb hpv hp haB haN hbB hbN
  have eA : den (mapMT (addRT a b) p) r = mapMd (q + 1) (Found.Pnp3134.addRS (den a r) (den b r)) := by
    rw [den_mapMT, den_addRT, hp]
    exact mapMod_md (q + 1) (Nat.zero_lt_succ q) _
  exact vb_qred q M N W D h8 h3 hW hP hS hAA hq2 hq1 h1 hDN _ ng p d r vA hng hpv hdv hp hD
    (Eq.mpr (congrArg (allB q) eA) (allB_mapMd q _))
    (Eq.mpr (congrArg (fun l : List Nat => l.length <= N) eA)
      (Nat.le_trans (Nat.le_of_eq (len_mapMd _ _)) (len_addRS N _ _ haN hbN))) hgB hgN

/-- **the value bound of the seed-field one.** -/
theorem vb_qoneT (q M N W D : Nat) (h8 : 8 <= W) (h3 : 3 * (6 * M + 2) + 2 <= W)
    (hW : cL M N + cL M N + 2 + (6 * M + 2) <= W) (hP : cP M N <= W) (hS : cS M N <= W)
    (hAA : q + q * q <= M) (hq2 : q + q <= M) (hq1 : Nat.lt (q + 1) M) (h1 : 1 <= D) (hDN : D + 1 <= N)
    (ng : Tm G (.list .nat)) (p d : Tm G .nat) (r : Env G)
    (hng : VB W ng r) (hpv : VB W p r) (hdv : VB W d r) (hp : den p r = q + 1) (hD : den d r = D)
    (hgB : allB q (den ng r)) (hgN : (den ng r).length <= N) :
    VB W (qoneT ng p d) r := by
  have hM : 6 * M + 2 <= W := le3 (6 * M + 2) W h3
  have hqM : q <= M := Nat.le_trans (Nat.le_add_right q q) hq2
  have hL : cL M N <= W := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
    (Nat.le_trans (Nat.le_add_right _ _) hW))
  have hN1 : 1 <= N := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le D)) hDN
  have hm : den (modT (.succ .zero) p) r = md (q + 1) 1 := by
    rw [den_modC, hp]
    exact cnt_md (q + 1) (Nat.zero_lt_succ q) 1
  have hmq : md (q + 1) 1 <= q := Nat.le_of_lt_succ (LibMod.md_lt (Nat.zero_lt_succ q) 1)
  have hP0 : Nat.lt 0 (den p r) := Eq.mpr (congrArg (Nat.lt 0) hp) (Nat.zero_lt_succ q)
  have hP1 : Nat.lt (den p r) M := Eq.mpr (congrArg (fun x => Nat.lt x M) hp) hq1
  have v1 : VB W (G := G) (.succ .zero) r := ⟨nb M W hM 1 (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le q)) (Nat.le_of_lt hq1)),
    nb M W hM 0 (Nat.zero_le M)⟩
  have vM := vb_modT M W h8 h3 (.succ .zero) p r v1 hpv hP0 hP1
  have vL : VB W (G := G) (.cons (modT (.succ .zero) p) .nil) r := by
    refine ⟨?_, vM, Nat.le_trans (Found.Pnp3005.codeL M N [] True.intro (Nat.zero_le N)) hL⟩
    show (cV (vc (.list .nat) [den (modT (.succ .zero) p) r])).length <= W
    rw [hm]
    exact Nat.le_trans (Found.Pnp3005.codeL M N [md (q + 1) 1] ⟨Nat.le_trans hmq hqM, True.intro⟩ hN1) hL
  have hlB : allB q (den (G := G) (.cons (modT (.succ .zero) p) .nil) r) := by
    show allB q [den (modT (.succ .zero) p) r]
    rw [hm]
    exact ⟨hmq, True.intro⟩
  exact vb_qred q M N W D h8 h3 hW hP hS hAA hq2 hq1 h1 hDN _ ng p d r vL hng hpv hdv hp hD hlB hN1 hgB hgN

/-- **the value bound of the seed-field zero.** -/
theorem vb_qzeroT (q M N W D : Nat) (h8 : 8 <= W) (h3 : 3 * (6 * M + 2) + 2 <= W)
    (hW : cL M N + cL M N + 2 + (6 * M + 2) <= W) (hP : cP M N <= W) (hS : cS M N <= W)
    (hAA : q + q * q <= M) (hq2 : q + q <= M) (hq1 : Nat.lt (q + 1) M) (h1 : 1 <= D) (hDN : D + 1 <= N)
    (ng : Tm G (.list .nat)) (p d : Tm G .nat) (r : Env G)
    (hng : VB W ng r) (hpv : VB W p r) (hdv : VB W d r) (hp : den p r = q + 1) (hD : den d r = D)
    (hgB : allB q (den ng r)) (hgN : (den ng r).length <= N) :
    VB W (qzeroT ng p d) r := by
  have hM : 6 * M + 2 <= W := le3 (6 * M + 2) W h3
  have hqM : q <= M := Nat.le_trans (Nat.le_add_right q q) hq2
  have hL : cL M N <= W := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
    (Nat.le_trans (Nat.le_add_right _ _) hW))
  have vN : VB W (G := G) (Tm.nil (t := .nat)) r := Nat.le_trans (Found.Pnp3005.codeL M N [] True.intro (Nat.zero_le N)) hL
  have vR := vb_remT q M N W D h8 h3 hW hP hS hAA hq2 hq1 h1 hDN .nil ng p d r vN hng hpv hdv hp hD True.intro (Nat.zero_le N) hgB hgN
  have eR : den (remT .nil ng p d) r = Found.Pnp3120.remF q (den ng r) D [] := by
    rw [den_remT q _ ng p d r hp, hD]
    rfl
  have hRB : allB M (den (G := G) (remT .nil ng p d) r) := Eq.mpr (congrArg (allB M) eR) (allB_mono q M hqM _ (allB_remF q _ D _))
  have hRN : (den (G := G) (remT .nil ng p d) r).length <= N := Eq.mpr (congrArg (fun l : List Nat => l.length <= N) eR)
    (Nat.le_trans (len_remF q _ D h1 _) (Nat.le_trans (Nat.le_succ D) hDN))
  exact vb_trimT M N W hM h8 hL _ r vR hRB hRN

end

end Found.Pnp3193

#print axioms Found.Pnp3193.vb_qred
#print axioms Found.Pnp3193.vb_qaddT
#print axioms Found.Pnp3193.vb_qoneT
#print axioms Found.Pnp3193.vb_qzeroT
