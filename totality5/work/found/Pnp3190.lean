/-
  T330 piece 3190. found/Pnp3190 -- chain 3, step C3-7 s4 (TLA9f-17d, route R2): the value bound of the seed-field power.
  powT o a ng p d e = fst (natrec e (o, (a, (ng, (p, d)))) stepP). With den ng = mapMd (q+1) (mulL q (g0 :: g)),
  den p = q + 1 and den d = |g| + 1 the natrec state after j steps is (powN … j, (A, …)) (Pnp3138.pow_run), each step
  satisfies the value bound (vb_stepP, Pnp3189) since the power has entries at most q and length at most D0 (Pnp3188),
  and so powT satisfies the value bound when |o|, |g| + 1 <= D0 and D0 + |a| + 1 <= N (vb_powT).
    * vb_powT.
  CIC dependence: none.
-/
import found.Pnp3189
namespace Found.Pnp3190
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp3001 (VB)
open Found.Pnp3005 (allB cL codeL allB_mono)
open Found.Pnp3006 (cP)
open Found.Pnp3055 (mapMd)
open Found.Pnp3057 (mulL)
open Found.Pnp3138 (powN SP stepP powT pow_run)
open Found.Pnp3159 (le3)
open Found.Pnp3169 (allB_mapMd)
open Found.Pnp3171 (cS)
open Found.Pnp3179 (cPP)
open Found.Pnp3188 (allB_powN len_powN cNN codeNN c3 code3 c4 code4 cSP codeSP)
open Found.Pnp3189 (leT leH len_NG vb_stepP)

section
variable {G : List Ty}

/-- **the value bound of the seed-field power.** -/
theorem vb_powT (q g0 M N W D0 : Nat) (g : List Nat) (h8 : 8 <= W) (h3 : 3 * (6 * M + 2) + 2 <= W)
    (hW : cL M N + cL M N + 2 + (6 * M + 2) <= W) (hP : cP M N <= W) (hPP : cPP M N <= W) (hS : cS M N <= W)
    (hSP : cSP M N <= W) (hAA : q + q * q <= M) (hq2 : q + q <= M) (hq1 : Nat.lt (q + 1) M)
    (hDM : g.length + 1 <= M) (hDN : g.length + 1 + 1 <= N)
    (o a ng : Tm G (.list .nat)) (p d e : Tm G .nat) (r : Env G)
    (vo : VB W o r) (va : VB W a r) (vng : VB W ng r) (vp : VB W p r) (vd : VB W d r) (ve : VB W e r)
    (hng : den ng r = mapMd (q + 1) (mulL q (g0 :: g))) (hp : den p r = q + 1) (hd : den d r = g.length + 1)
    (hoB : allB q (den o r)) (hoN : (den o r).length <= D0) (haB : allB q (den a r)) (hgD : g.length + 1 <= D0)
    (hAN : D0 + (den a r).length + 1 <= N) :
    VB W (powT o a ng p d e) r := by
  have hM : 6 * M + 2 <= W := le3 (6 * M + 2) W h3
  have hqM : q <= M := Nat.le_trans (Nat.le_add_right q q) hq2
  have hP1M : q + 1 <= M := Nat.le_of_lt hq1
  have hc4 : c4 M N <= W := Nat.le_trans (leT _ _) hSP
  have hc3 : c3 M N <= W := Nat.le_trans (leT _ _) hc4
  have hcN : cNN M <= W := Nat.le_trans (leT _ _) hc3
  have hL : cL M N <= W := Nat.le_trans (leH _ _) hSP
  have hcl : forall u : List Nat, allB M u -> u.length <= N -> (cV (vc (.list .nat) u)).length <= W := fun u hu hn =>
    Nat.le_trans (codeL M N u hu hn) hL
  have hNG : allB q (mapMd (q + 1) (mulL q (g0 :: g))) := allB_mapMd q _
  have hNGN : (mapMd (q + 1) (mulL q (g0 :: g))).length <= N :=
    Nat.le_trans (Nat.le_of_eq (len_NG q g0 g)) (Nat.le_trans (Nat.le_succ _) hDN)
  have hD0N : D0 <= N := Nat.le_trans (Nat.le_add_right D0 _) (Nat.le_trans (Nat.le_succ _) hAN)
  have hAN0 : (den a r).length <= N := Nat.le_trans (Nat.le_add_left _ D0) (Nat.le_trans (Nat.le_succ _) hAN)
  have hpw : forall j : Nat, allB q (powN q (g0 :: g) (den a r) (den o r) j) /\ (powN q (g0 :: g) (den a r) (den o r) j).length <= D0 :=
    fun j => ⟨allB_powN q g0 g (den a r) (den o r) hoB j, len_powN q g0 g (den a r) (den o r) D0 hoN hgD j⟩
  have ez : den (G := G) (.pair o (.pair a (.pair ng (.pair p d)))) r =
      ((den o r, (den a r, (mapMd (q + 1) (mulL q (g0 :: g)), (q + 1, g.length + 1)))) : Ty.D SP) := by
    show ((den o r, (den a r, (den ng r, (den p r, den d r)))) : Ty.D SP) = _
    rw [hng, hp, hd]
  have ej : forall j : Nat, nrec (den (G := G) (.pair o (.pair a (.pair ng (.pair p d)))) r)
      (fun i acc => den (G := SP :: .nat :: G) stepP (Env.cons acc (Env.cons i r))) j =
      ((powN q (g0 :: g) (den a r) (den o r) j, (den a r, (mapMd (q + 1) (mulL q (g0 :: g)), (q + 1, g.length + 1)))) : Ty.D SP) :=
    fun j => (congrArg (fun s : Ty.D SP => nrec s (fun i acc => den (G := SP :: .nat :: G) stepP (Env.cons acc (Env.cons i r))) j) ez).trans
      (pow_run r q g0 g (den a r) _ (den o r) _ rfl rfl j)
  have hst : forall j : Nat, (cV (vc SP ((powN q (g0 :: g) (den a r) (den o r) j, (den a r, (mapMd (q + 1) (mulL q (g0 :: g)),
      (q + 1, g.length + 1)))) : Ty.D SP))).length <= W := fun j =>
    Nat.le_trans (codeSP M N _ _ _ (q + 1) (g.length + 1) (allB_mono q M hqM _ (hpw j).1) (Nat.le_trans (hpw j).2 hD0N)
      (allB_mono q M hqM _ haB) hAN0 (allB_mono q M hqM _ hNG) hNGN hP1M hDM) hSP
  have vNN : VB W (G := G) (.pair p d) r := by
    refine ⟨?_, vp, vd⟩
    show (cV (vc (.prod .nat .nat) ((den p r, den d r) : Ty.D (.prod .nat .nat)))).length <= W
    rw [hp, hd]
    exact Nat.le_trans (codeNN M (q + 1) (g.length + 1) hP1M hDM) hcN
  have v3 : VB W (G := G) (.pair ng (.pair p d)) r := by
    refine ⟨?_, vng, vNN⟩
    show (cV (vc (.prod (.list .nat) (.prod .nat .nat)) ((den ng r, (den p r, den d r)) : Ty.D (.prod (.list .nat) (.prod .nat .nat))))).length <= W
    rw [hng, hp, hd]
    exact Nat.le_trans (code3 M N _ (q + 1) (g.length + 1) (allB_mono q M hqM _ hNG) hNGN hP1M hDM) hc3
  have v4 : VB W (G := G) (.pair a (.pair ng (.pair p d))) r := by
    refine ⟨?_, va, v3⟩
    show (cV (vc (.prod (.list .nat) (.prod (.list .nat) (.prod .nat .nat)))
      ((den a r, (den ng r, (den p r, den d r))) : Ty.D (.prod (.list .nat) (.prod (.list .nat) (.prod .nat .nat)))))).length <= W
    rw [hng, hp, hd]
    exact Nat.le_trans (code4 M N _ _ (q + 1) (g.length + 1) (allB_mono q M hqM _ haB) hAN0 (allB_mono q M hqM _ hNG) hNGN hP1M hDM) hc4
  have vZ : VB W (G := G) (.pair o (.pair a (.pair ng (.pair p d)))) r := by
    refine ⟨?_, vo, v4⟩
    refine Eq.mpr (congrArg (fun s : Ty.D SP => (cV (vc SP s)).length <= W) ez) ?_
    exact Nat.le_trans (codeSP M N _ _ _ (q + 1) (g.length + 1) (allB_mono q M hqM _ hoB) (Nat.le_trans hoN hD0N)
      (allB_mono q M hqM _ haB) hAN0 (allB_mono q M hqM _ hNG) hNGN hP1M hDM) hSP
  have vR : VB W (G := G) (.natrec e (.pair o (.pair a (.pair ng (.pair p d)))) stepP) r := by
    refine ⟨?_, ve, vZ, fun j _ => ?_⟩
    · refine Eq.mpr (congrArg (fun s : Ty.D SP => (cV (vc SP s)).length <= W) (ej (den e r))) ?_
      exact hst (den e r)
    · refine Eq.mpr (congrArg (fun s : Ty.D SP => VB W stepP (Env.cons (t := SP) s (Env.cons (t := .nat) j r))) (ej j)) ?_
      exact vb_stepP q g0 M N W g h8 h3 hW hP hPP hS hSP hAA hq2 hq1 hDM hDN r _ (den a r) j (hpw j).1 haB
        (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (hpw j).2 _) 1) hAN)
  refine ⟨?_, vR⟩
  show (cV (vc (.list .nat) (nrec (den (G := G) (.pair o (.pair a (.pair ng (.pair p d)))) r)
    (fun i acc => den (G := SP :: .nat :: G) stepP (Env.cons acc (Env.cons i r))) (den e r)).1)).length <= W
  rw [ej (den e r)]
  exact hcl _ (allB_mono q M hqM _ (hpw (den e r)).1) (Nat.le_trans (hpw (den e r)).2 hD0N)

end

end Found.Pnp3190

#print axioms Found.Pnp3190.vb_powT
