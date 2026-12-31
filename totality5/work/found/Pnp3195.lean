/-
  T330 piece 3195. found/Pnp3195 -- chain 3, step C3-7 s4 (TLA9f-18c, route R2): the value bound of trcT. Every trace
  trcN q (g0 :: g) C e is the zero or a seed-field sum, so its entries are at most q and its length at most |g| + 1
  (allB_trcN, len_trcN). Along the natrec of trcT one step stepT sends trcN e to trcN (e + 1) (stepT_val, from
  trc_run of Pnp3141) and satisfies the value bound (vb_stepT: the inner power by vb_powT of Pnp3190, the one and the sum
  by Pnp3193), so trcT satisfies the value bound when 2 (|g| + 1) + 1 <= N (vb_trcT).
    * allB_trcN, len_trcN, stepT_val, vb_stepT, vb_trcT.
  CIC dependence: none.
-/
import found.Pnp3194
namespace Found.Pnp3195
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp3001 (VB)
open Found.Pnp3002 (nb)
open Found.Pnp3005 (allB cL codeL allB_mono)
open Found.Pnp3006 (cP)
open Found.Pnp3055 (mapMd)
open Found.Pnp3057 (mulL)
open Found.Pnp3138 (powT den_powT)
open Found.Pnp3140 (trcN qoneN)
open Found.Pnp3141 (ST stepT trcT trc_run qoneT qzeroT den_qoneT den_qzeroT)
open Found.Pnp3159 (le3)
open Found.Pnp3169 (allB_mapMd)
open Found.Pnp3171 (cS)
open Found.Pnp3179 (cPP)
open Found.Pnp3188 (allB_powN len_powN cNN codeNN c3 code3 c4 code4 cSP codeSP)
open Found.Pnp3189 (leT leH len_NG)
open Found.Pnp3190 (vb_powT)
open Found.Pnp3193 (vb_qaddT vb_qoneT vb_qzeroT)
open Found.Pnp3194 (h1g allB_qaddN len_qaddN allB_qzeroN len_qzeroN allB_qoneN len_qoneN)

theorem allB_trcN (q g0 : Nat) (g C : List Nat) : forall e : Nat, allB q (trcN q (g0 :: g) C e)
  | 0 => allB_qzeroN q g0 g
  | _ + 1 => allB_qaddN q g0 g C _

theorem len_trcN (q g0 : Nat) (g C : List Nat) : forall e : Nat, (trcN q (g0 :: g) C e).length <= g.length + 1
  | 0 => len_qzeroN q g0 g
  | _ + 1 => len_qaddN q g0 g C _

section
variable {G : List Ty}

theorem stepT_val (r : Env G) (q g0 : Nat) (g C : List Nat) (j : Nat) :
    den (G := ST :: .nat :: G) stepT (Env.cons (t := ST) ((trcN q (g0 :: g) C j, (C, (mapMd (q + 1) (mulL q (g0 :: g)), (q + 1, g.length + 1)))) : Ty.D ST) (Env.cons (t := .nat) j r)) =
      ((trcN q (g0 :: g) C (j + 1), (C, (mapMd (q + 1) (mulL q (g0 :: g)), (q + 1, g.length + 1)))) : Ty.D ST) :=
  (congrArg (fun s : Ty.D ST => den (G := ST :: .nat :: G) stepT (Env.cons (t := ST) s (Env.cons (t := .nat) j r)))
    (trc_run r q g0 g C _ _ rfl rfl j)).symm.trans (trc_run r q g0 g C _ _ rfl rfl (j + 1))

/-- **one trace step satisfies the value bound.** -/
theorem vb_stepT (q g0 M N W : Nat) (g : List Nat) (h8 : 8 <= W) (h3 : 3 * (6 * M + 2) + 2 <= W)
    (hW : cL M N + cL M N + 2 + (6 * M + 2) <= W) (hP : cP M N <= W) (hPP : cPP M N <= W) (hS : cS M N <= W)
    (hSP : cSP M N <= W) (hAA : q + q * q <= M) (hq2 : q + q <= M) (hq1 : Nat.lt (q + 1) M)
    (hDM : g.length + 1 <= M) (hN2 : g.length + 1 + (g.length + 1) + 1 <= N)
    (r : Env G) (C : List Nat) (j : Nat) (hCB : allB q C) (hCN : C.length <= N) :
    VB W stepT (Env.cons (t := ST) ((trcN q (g0 :: g) C j, (C, (mapMd (q + 1) (mulL q (g0 :: g)), (q + 1, g.length + 1)))) : Ty.D ST) (Env.cons (t := .nat) j r)) := by
  have hM : 6 * M + 2 <= W := le3 (6 * M + 2) W h3
  have hqM : q <= M := Nat.le_trans (Nat.le_add_right q q) hq2
  have hP1M : q + 1 <= M := Nat.le_of_lt hq1
  have hc4 : c4 M N <= W := Nat.le_trans (leT _ _) hSP
  have hc3 : c3 M N <= W := Nat.le_trans (leT _ _) hc4
  have hcNN : cNN M <= W := Nat.le_trans (leT _ _) hc3
  have hL : cL M N <= W := Nat.le_trans (leH _ _) hSP
  have hcl : forall u : List Nat, allB M u -> u.length <= N -> (cV (vc (.list .nat) u)).length <= W := fun u hu hn =>
    Nat.le_trans (codeL M N u hu hn) hL
  have hDN : g.length + 1 + 1 <= N :=
    Nat.le_trans (Nat.add_le_add_right (Nat.le_add_right (g.length + 1) (g.length + 1)) 1) hN2
  have hG1N : g.length + 1 <= N := Nat.le_trans (Nat.le_succ _) hDN
  have hNG : allB q (mapMd (q + 1) (mulL q (g0 :: g))) := allB_mapMd q _
  have hNGN : (mapMd (q + 1) (mulL q (g0 :: g))).length <= N := Nat.le_trans (Nat.le_of_eq (len_NG q g0 g)) hG1N
  have htB := allB_trcN q g0 g C j
  have htN : (trcN q (g0 :: g) C j).length <= N := Nat.le_trans (len_trcN q g0 g C j) hG1N
  have v0 : VB W (G := ST :: .nat :: G) (.var .z) (Env.cons (t := ST) ((trcN q (g0 :: g) C j, (C, (mapMd (q + 1) (mulL q (g0 :: g)), (q + 1, g.length + 1)))) : Ty.D ST) (Env.cons (t := .nat) j r)) :=
    Nat.le_trans (codeSP M N _ C _ (q + 1) (g.length + 1) (allB_mono q M hqM _ htB) htN (allB_mono q M hqM _ hCB) hCN
      (allB_mono q M hqM _ hNG) hNGN hP1M hDM) hSP
  have v1 : VB W (G := ST :: .nat :: G) (.snd (.var .z)) (Env.cons (t := ST) ((trcN q (g0 :: g) C j, (C, (mapMd (q + 1) (mulL q (g0 :: g)), (q + 1, g.length + 1)))) : Ty.D ST) (Env.cons (t := .nat) j r)) :=
    ⟨Nat.le_trans (code4 M N C _ (q + 1) (g.length + 1) (allB_mono q M hqM _ hCB) hCN (allB_mono q M hqM _ hNG) hNGN hP1M hDM) hc4, v0⟩
  have v2 : VB W (G := ST :: .nat :: G) (.snd (.snd (.var .z))) (Env.cons (t := ST) ((trcN q (g0 :: g) C j, (C, (mapMd (q + 1) (mulL q (g0 :: g)), (q + 1, g.length + 1)))) : Ty.D ST) (Env.cons (t := .nat) j r)) :=
    ⟨Nat.le_trans (code3 M N _ (q + 1) (g.length + 1) (allB_mono q M hqM _ hNG) hNGN hP1M hDM) hc3, v1⟩
  have v3 : VB W (G := ST :: .nat :: G) (.snd (.snd (.snd (.var .z)))) (Env.cons (t := ST) ((trcN q (g0 :: g) C j, (C, (mapMd (q + 1) (mulL q (g0 :: g)), (q + 1, g.length + 1)))) : Ty.D ST) (Env.cons (t := .nat) j r)) :=
    ⟨Nat.le_trans (codeNN M (q + 1) (g.length + 1) hP1M hDM) hcNN, v2⟩
  have vX : VB W (G := ST :: .nat :: G) (.fst (.snd (.snd (.var .z)))) (Env.cons (t := ST) ((trcN q (g0 :: g) C j, (C, (mapMd (q + 1) (mulL q (g0 :: g)), (q + 1, g.length + 1)))) : Ty.D ST) (Env.cons (t := .nat) j r)) :=
    ⟨by exact hcl _ (allB_mono q M hqM _ hNG) hNGN, v2⟩
  have vY : VB W (G := ST :: .nat :: G) (.fst (.snd (.snd (.snd (.var .z))))) (Env.cons (t := ST) ((trcN q (g0 :: g) C j, (C, (mapMd (q + 1) (mulL q (g0 :: g)), (q + 1, g.length + 1)))) : Ty.D ST) (Env.cons (t := .nat) j r)) :=
    ⟨by exact nb M W hM (q + 1) hP1M, v3⟩
  have vZ : VB W (G := ST :: .nat :: G) (.snd (.snd (.snd (.snd (.var .z))))) (Env.cons (t := ST) ((trcN q (g0 :: g) C j, (C, (mapMd (q + 1) (mulL q (g0 :: g)), (q + 1, g.length + 1)))) : Ty.D ST) (Env.cons (t := .nat) j r)) :=
    ⟨by exact nb M W hM (g.length + 1) hDM, v3⟩
  have vA : VB W (G := ST :: .nat :: G) (.fst (.var .z)) (Env.cons (t := ST) ((trcN q (g0 :: g) C j, (C, (mapMd (q + 1) (mulL q (g0 :: g)), (q + 1, g.length + 1)))) : Ty.D ST) (Env.cons (t := .nat) j r)) :=
    ⟨by exact hcl _ (allB_mono q M hqM _ htB) htN, v0⟩
  have vC : VB W (G := ST :: .nat :: G) (.fst (.snd (.var .z))) (Env.cons (t := ST) ((trcN q (g0 :: g) C j, (C, (mapMd (q + 1) (mulL q (g0 :: g)), (q + 1, g.length + 1)))) : Ty.D ST) (Env.cons (t := .nat) j r)) :=
    ⟨by exact hcl C (allB_mono q M hqM _ hCB) hCN, v1⟩
  have vO := vb_qoneT q M N W (g.length + 1) h8 h3 hW hP hS hAA hq2 hq1 (h1g g) hDN
    (G := ST :: .nat :: G) (.fst (.snd (.snd (.var .z)))) (.fst (.snd (.snd (.snd (.var .z))))) (.snd (.snd (.snd (.snd (.var .z)))))
    (Env.cons (t := ST) ((trcN q (g0 :: g) C j, (C, (mapMd (q + 1) (mulL q (g0 :: g)), (q + 1, g.length + 1)))) : Ty.D ST) (Env.cons (t := .nat) j r)) vX vY vZ rfl rfl (by exact hNG) (by exact hNGN)
  have eO := den_qoneT (G := ST :: .nat :: G) q g0 g (.fst (.snd (.snd (.var .z)))) (.fst (.snd (.snd (.snd (.var .z)))))
    (.snd (.snd (.snd (.snd (.var .z))))) (Env.cons (t := ST) ((trcN q (g0 :: g) C j, (C, (mapMd (q + 1) (mulL q (g0 :: g)), (q + 1, g.length + 1)))) : Ty.D ST) (Env.cons (t := .nat) j r)) rfl rfl rfl
  have hoB : allB q (den (G := ST :: .nat :: G) (qoneT (.fst (.snd (.snd (.var .z)))) (.fst (.snd (.snd (.snd (.var .z)))))
      (.snd (.snd (.snd (.snd (.var .z)))))) (Env.cons (t := ST) ((trcN q (g0 :: g) C j, (C, (mapMd (q + 1) (mulL q (g0 :: g)), (q + 1, g.length + 1)))) : Ty.D ST) (Env.cons (t := .nat) j r))) := Eq.mpr (congrArg (allB q) eO) (allB_qoneN q g0 g)
  have hoN : (den (G := ST :: .nat :: G) (qoneT (.fst (.snd (.snd (.var .z)))) (.fst (.snd (.snd (.snd (.var .z)))))
      (.snd (.snd (.snd (.snd (.var .z)))))) (Env.cons (t := ST) ((trcN q (g0 :: g) C j, (C, (mapMd (q + 1) (mulL q (g0 :: g)), (q + 1, g.length + 1)))) : Ty.D ST) (Env.cons (t := .nat) j r))).length <= g.length + 1 :=
    Eq.mpr (congrArg (fun l : List Nat => l.length <= g.length + 1) eO) (len_qoneN q g0 g)
  have vP := vb_powT q g0 M N W (g.length + 1) g h8 h3 hW hP hPP hS hSP hAA hq2 hq1 hDM hDN
    (G := ST :: .nat :: G) (qoneT (.fst (.snd (.snd (.var .z)))) (.fst (.snd (.snd (.snd (.var .z))))) (.snd (.snd (.snd (.snd (.var .z))))))
    (.fst (.var .z)) (.fst (.snd (.snd (.var .z)))) (.fst (.snd (.snd (.snd (.var .z))))) (.snd (.snd (.snd (.snd (.var .z)))))
    (.fst (.snd (.snd (.snd (.var .z))))) (Env.cons (t := ST) ((trcN q (g0 :: g) C j, (C, (mapMd (q + 1) (mulL q (g0 :: g)), (q + 1, g.length + 1)))) : Ty.D ST) (Env.cons (t := .nat) j r)) vO vA vX vY vZ vY rfl rfl rfl hoB hoN (by exact htB) (Nat.le_refl _)
    (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left (len_trcN q g0 g C j) (g.length + 1)) 1) hN2)
  have eP := den_powT (G := ST :: .nat :: G) q g0 g
    (qoneT (.fst (.snd (.snd (.var .z)))) (.fst (.snd (.snd (.snd (.var .z))))) (.snd (.snd (.snd (.snd (.var .z))))))
    (.fst (.var .z)) (.fst (.snd (.snd (.var .z)))) (.fst (.snd (.snd (.snd (.var .z))))) (.snd (.snd (.snd (.snd (.var .z)))))
    (.fst (.snd (.snd (.snd (.var .z))))) (Env.cons (t := ST) ((trcN q (g0 :: g) C j, (C, (mapMd (q + 1) (mulL q (g0 :: g)), (q + 1, g.length + 1)))) : Ty.D ST) (Env.cons (t := .nat) j r)) rfl rfl rfl
  have vQ := vb_qaddT q M N W (g.length + 1) h8 h3 hW hP hPP hS hAA hq2 hq1 (h1g g) hDN
    (G := ST :: .nat :: G) (.fst (.snd (.var .z)))
    (powT (qoneT (.fst (.snd (.snd (.var .z)))) (.fst (.snd (.snd (.snd (.var .z))))) (.snd (.snd (.snd (.snd (.var .z))))))
      (.fst (.var .z)) (.fst (.snd (.snd (.var .z)))) (.fst (.snd (.snd (.snd (.var .z))))) (.snd (.snd (.snd (.snd (.var .z)))))
      (.fst (.snd (.snd (.snd (.var .z))))))
    (.fst (.snd (.snd (.var .z)))) (.fst (.snd (.snd (.snd (.var .z))))) (.snd (.snd (.snd (.snd (.var .z)))))
    (Env.cons (t := ST) ((trcN q (g0 :: g) C j, (C, (mapMd (q + 1) (mulL q (g0 :: g)), (q + 1, g.length + 1)))) : Ty.D ST) (Env.cons (t := .nat) j r)) vC vP vX vY vZ rfl rfl (by exact hCB) (by exact hCN)
    (Eq.mpr (congrArg (allB q) eP) (allB_powN q g0 g _ _ hoB _))
    (Eq.mpr (congrArg (fun l : List Nat => l.length <= N) eP)
      (Nat.le_trans (len_powN q g0 g _ _ (g.length + 1) hoN (Nat.le_refl _) _) hG1N))
    (by exact hNG) (by exact hNGN)
  refine ⟨?_, vQ, v1⟩
  refine Eq.mpr (congrArg (fun s : Ty.D ST => (cV (vc ST s)).length <= W) (stepT_val r q g0 g C j)) ?_
  exact Nat.le_trans (codeSP M N _ C _ (q + 1) (g.length + 1) (allB_mono q M hqM _ (allB_trcN q g0 g C (j + 1)))
    (Nat.le_trans (len_trcN q g0 g C (j + 1)) hG1N) (allB_mono q M hqM _ hCB) hCN
    (allB_mono q M hqM _ hNG) hNGN hP1M hDM) hSP

/-- **the value bound of trcT.** -/
theorem vb_trcT (q g0 M N W : Nat) (g : List Nat) (h8 : 8 <= W) (h3 : 3 * (6 * M + 2) + 2 <= W)
    (hW : cL M N + cL M N + 2 + (6 * M + 2) <= W) (hP : cP M N <= W) (hPP : cPP M N <= W) (hS : cS M N <= W)
    (hSP : cSP M N <= W) (hAA : q + q * q <= M) (hq2 : q + q <= M) (hq1 : Nat.lt (q + 1) M)
    (hDM : g.length + 1 <= M) (hN2 : g.length + 1 + (g.length + 1) + 1 <= N)
    (c ng : Tm G (.list .nat)) (p d E : Tm G .nat) (r : Env G)
    (vc0 : VB W c r) (vng : VB W ng r) (vp : VB W p r) (vd : VB W d r) (vE : VB W E r)
    (hng : den ng r = mapMd (q + 1) (mulL q (g0 :: g))) (hp : den p r = q + 1) (hd : den d r = g.length + 1)
    (hCB : allB q (den c r)) (hCN : (den c r).length <= N) :
    VB W (trcT c ng p d E) r := by
  have hqM : q <= M := Nat.le_trans (Nat.le_add_right q q) hq2
  have hP1M : q + 1 <= M := Nat.le_of_lt hq1
  have hc4 : c4 M N <= W := Nat.le_trans (leT _ _) hSP
  have hc3 : c3 M N <= W := Nat.le_trans (leT _ _) hc4
  have hcNN : cNN M <= W := Nat.le_trans (leT _ _) hc3
  have hL : cL M N <= W := Nat.le_trans (leH _ _) hSP
  have hDN : g.length + 1 + 1 <= N :=
    Nat.le_trans (Nat.add_le_add_right (Nat.le_add_right (g.length + 1) (g.length + 1)) 1) hN2
  have hG1N : g.length + 1 <= N := Nat.le_trans (Nat.le_succ _) hDN
  have hNG : allB q (mapMd (q + 1) (mulL q (g0 :: g))) := allB_mapMd q _
  have hNGN : (mapMd (q + 1) (mulL q (g0 :: g))).length <= N := Nat.le_trans (Nat.le_of_eq (len_NG q g0 g)) hG1N
  have hst : forall j : Nat, (cV (vc ST ((trcN q (g0 :: g) (den c r) j, (den c r, (mapMd (q + 1) (mulL q (g0 :: g)),
      (q + 1, g.length + 1)))) : Ty.D ST))).length <= W :=
    fun j => Nat.le_trans (codeSP M N _ _ _ (q + 1) (g.length + 1) (allB_mono q M hqM _ (allB_trcN q g0 g _ j))
      (Nat.le_trans (len_trcN q g0 g _ j) hG1N) (allB_mono q M hqM _ hCB) hCN (allB_mono q M hqM _ hNG) hNGN hP1M hDM) hSP
  have vNN : VB W (G := G) (.pair p d) r := by
    refine ⟨?_, vp, vd⟩
    show (cV (vc (.prod .nat .nat) ((den p r, den d r) : Ty.D (.prod .nat .nat)))).length <= W
    rw [hp, hd]
    exact Nat.le_trans (codeNN M (q + 1) (g.length + 1) hP1M hDM) hcNN
  have v3 : VB W (G := G) (.pair ng (.pair p d)) r := by
    refine ⟨?_, vng, vNN⟩
    show (cV (vc (.prod (.list .nat) (.prod .nat .nat)) ((den ng r, (den p r, den d r)) : Ty.D (.prod (.list .nat) (.prod .nat .nat))))).length <= W
    rw [hng, hp, hd]
    exact Nat.le_trans (code3 M N _ (q + 1) (g.length + 1) (allB_mono q M hqM _ hNG) hNGN hP1M hDM) hc3
  have v4 : VB W (G := G) (.pair c (.pair ng (.pair p d))) r := by
    refine ⟨?_, vc0, v3⟩
    show (cV (vc (.prod (.list .nat) (.prod (.list .nat) (.prod .nat .nat)))
      ((den c r, (den ng r, (den p r, den d r))) : Ty.D (.prod (.list .nat) (.prod (.list .nat) (.prod .nat .nat)))))).length <= W
    rw [hng, hp, hd]
    exact Nat.le_trans (code4 M N _ _ (q + 1) (g.length + 1) (allB_mono q M hqM _ hCB) hCN (allB_mono q M hqM _ hNG) hNGN hP1M hDM) hc4
  have vz := vb_qzeroT q M N W (g.length + 1) h8 h3 hW hP hS hAA hq2 hq1 (h1g g) hDN ng p d r vng vp vd hp hd
    (Eq.mpr (congrArg (allB q) hng) hNG) (Eq.mpr (congrArg (fun l : List Nat => l.length <= N) hng) hNGN)
  have ez : den (G := G) (.pair (qzeroT ng p d) (.pair c (.pair ng (.pair p d)))) r =
      ((Found.Pnp3140.qzeroN q (g0 :: g), (den c r, (mapMd (q + 1) (mulL q (g0 :: g)), (q + 1, g.length + 1)))) : Ty.D ST) := by
    show ((den (qzeroT ng p d) r, (den c r, (den ng r, (den p r, den d r)))) : Ty.D ST) = _
    rw [den_qzeroT q g0 g ng p d r hp hng hd, hng, hp, hd]
  have ej : forall j : Nat, nrec (den (G := G) (.pair (qzeroT ng p d) (.pair c (.pair ng (.pair p d)))) r)
      (fun i acc => den (G := ST :: .nat :: G) stepT (Env.cons acc (Env.cons i r))) j =
      ((trcN q (g0 :: g) (den c r) j, (den c r, (mapMd (q + 1) (mulL q (g0 :: g)), (q + 1, g.length + 1)))) : Ty.D ST) :=
    fun j => (congrArg (fun s : Ty.D ST => nrec s (fun i acc => den (G := ST :: .nat :: G) stepT (Env.cons acc (Env.cons i r))) j) ez).trans
      (trc_run r q g0 g (den c r) _ _ rfl rfl j)
  have vZ : VB W (G := G) (.pair (qzeroT ng p d) (.pair c (.pair ng (.pair p d)))) r := by
    refine ⟨?_, vz, v4⟩
    refine Eq.mpr (congrArg (fun s : Ty.D ST => (cV (vc ST s)).length <= W) ez) ?_
    exact hst 0
  have vR : VB W (G := G) (.natrec E (.pair (qzeroT ng p d) (.pair c (.pair ng (.pair p d)))) stepT) r := by
    refine ⟨?_, vE, vZ, fun j _ => ?_⟩
    · refine Eq.mpr (congrArg (fun s : Ty.D ST => (cV (vc ST s)).length <= W) (ej (den E r))) ?_
      exact hst (den E r)
    · refine Eq.mpr (congrArg (fun s : Ty.D ST => VB W stepT (Env.cons (t := ST) s (Env.cons (t := .nat) j r))) (ej j)) ?_
      exact vb_stepT q g0 M N W g h8 h3 hW hP hPP hS hSP hAA hq2 hq1 hDM hN2 r (den c r) j hCB hCN
  refine ⟨?_, vR⟩
  show (cV (vc (.list .nat) (nrec (den (G := G) (.pair (qzeroT ng p d) (.pair c (.pair ng (.pair p d)))) r)
    (fun i acc => den (G := ST :: .nat :: G) stepT (Env.cons acc (Env.cons i r))) (den E r)).1)).length <= W
  rw [ej (den E r)]
  exact Nat.le_trans (codeL M N _ (allB_mono q M hqM _ (allB_trcN q g0 g _ (den E r))) (Nat.le_trans (len_trcN q g0 g _ (den E r)) hG1N)) hL

end

end Found.Pnp3195

#print axioms Found.Pnp3195.allB_trcN
#print axioms Found.Pnp3195.len_trcN
#print axioms Found.Pnp3195.stepT_val
#print axioms Found.Pnp3195.vb_stepT
#print axioms Found.Pnp3195.vb_trcT
