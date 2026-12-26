/-
  T330 piece 3183. found/Pnp3183 -- chain 3, step C3-7 s4 (TLA9f-16z4, route R2): the value bound of the seed-field
  product. qmulT a b ng p d = trimT (remT (trimT (mulLT a b p)) ng p d). The product mulLT has entries at most q and
  length at most |a| + |b| (Pnp3182), trimming keeps both (Pnp3177), the remainder has entries at most q and length at
  most D (Pnp3169), so each stage satisfies the value bound (vb_mulLT, vb_trimT, vb_remT, vb_trimT) and so does qmulT
  when den p = q + 1, den d = D with 1 <= D, D + 1 <= N, the entries of a, b, ng are at most q, |a| + |b| + 1 <= N,
  |ng| <= N, q + q q <= M, q + q <= M, q + 1 < M and W covers the code bounds (vb_qmulT).
    * vb_qmulT.
  CIC dependence: none.
-/
import found.Pnp3182
namespace Found.Pnp3183
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp3001 (VB)
open Found.Pnp3005 (allB cL allB_mono)
open Found.Pnp3006 (cP)
open Found.Pnp3124 (remT den_remT)
open Found.Pnp3132 (mulLN trimN)
open Found.Pnp3134 (mulLT den_mulLT red_mulLN)
open Found.Pnp3136 (trimT den_trimT qmulT)
open Found.Pnp3159 (le3)
open Found.Pnp3169 (allB_remF len_remF)
open Found.Pnp3171 (cS)
open Found.Pnp3172 (vb_remT)
open Found.Pnp3177 (vb_trimT allB_trimN len_trimN)
open Found.Pnp3179 (cPP)
open Found.Pnp3182 (vb_mulLT red_allB len_mulLN)

section
variable {G : List Ty}

/-- **the value bound of the seed-field product.** -/
theorem vb_qmulT (q M N W D : Nat) (h8 : 8 <= W) (h3 : 3 * (6 * M + 2) + 2 <= W)
    (hW : cL M N + cL M N + 2 + (6 * M + 2) <= W) (hP : cP M N <= W) (hPP : cPP M N <= W) (hS : cS M N <= W)
    (hAA : q + q * q <= M) (hq2 : q + q <= M) (hq1 : Nat.lt (q + 1) M) (h1 : 1 <= D) (hDN : D + 1 <= N)
    (a b ng : Tm G (.list .nat)) (p d : Tm G .nat) (r : Env G)
    (ha : VB W a r) (hb : VB W b r) (hng : VB W ng r) (hpv : VB W p r) (hdv : VB W d r)
    (hp : den p r = q + 1) (hD : den d r = D)
    (haB : allB q (den a r)) (hbB : allB q (den b r)) (hgB : allB q (den ng r))
    (hN : (den a r).length + (den b r).length + 1 <= N) (hgN : (den ng r).length <= N) :
    VB W (qmulT a b ng p d) r := by
  have hM : 6 * M + 2 <= W := le3 (6 * M + 2) W h3
  have hqM : q <= M := Nat.le_trans (Nat.le_add_right q q) hq2
  have hqq : Nat.mul q q <= M := Nat.le_trans (Nat.le_add_left (q * q) q) hAA
  have hL : cL M N <= W := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
    (Nat.le_trans (Nat.le_add_right _ _) hW))
  have vM := vb_mulLT q M N W h8 h3 hW hPP hS hqq hq2 hq1 a b p r ha hb hpv hp haB hbB hN
  have eM := den_mulLT q a b p r hp
  have hMB : allB q (den (mulLT a b p) r) := Eq.mpr (congrArg (allB q) eM) (red_allB q _ (red_mulLN q (den b r) (den a r)))
  have hMN : (den (mulLT a b p) r).length <= N := Eq.mpr (congrArg (fun l : List Nat => l.length <= N) eM)
    (Nat.le_trans (len_mulLN q (den b r) (den a r)) (Nat.le_trans (Nat.le_succ _) hN))
  have vT1 := vb_trimT M N W hM h8 hL (mulLT a b p) r vM (allB_mono q M hqM _ hMB) hMN
  have eT1 := den_trimT (mulLT a b p) r
  have hT1B : allB q (den (trimT (mulLT a b p)) r) := Eq.mpr (congrArg (allB q) eT1) (allB_trimN q _ hMB)
  have hT1N : (den (trimT (mulLT a b p)) r).length <= N := Eq.mpr (congrArg (fun l : List Nat => l.length <= N) eT1)
    (Nat.le_trans (len_trimN _) hMN)
  have vR := vb_remT q M N W D h8 h3 hW hP hS hAA hq2 hq1 h1 hDN (trimT (mulLT a b p)) ng p d r vT1 hng hpv hdv hp hD
    hT1B hT1N hgB hgN
  have eR : den (remT (trimT (mulLT a b p)) ng p d) r = Found.Pnp3120.remF q (den ng r) D (den (trimT (mulLT a b p)) r) := by
    rw [den_remT q _ ng p d r hp, hD]
  have hRB : allB M (den (remT (trimT (mulLT a b p)) ng p d) r) := Eq.mpr (congrArg (allB M) eR)
    (allB_mono q M hqM _ (allB_remF q _ D _))
  have hRN : (den (remT (trimT (mulLT a b p)) ng p d) r).length <= N := Eq.mpr (congrArg (fun l : List Nat => l.length <= N) eR)
    (Nat.le_trans (len_remF q _ D h1 _) (Nat.le_trans (Nat.le_succ D) hDN))
  exact vb_trimT M N W hM h8 hL _ r vR hRB hRN

end

end Found.Pnp3183

#print axioms Found.Pnp3183.vb_qmulT
