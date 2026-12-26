/-
  T330 piece 3189. found/Pnp3189 -- chain 3, step C3-7 s4 (TLA9f-17c, route R2): the value bound of the seed-field power.
  One step stepP of powT on the state (acc, (A, (NG, (q+1, D)))) with NG = mapMd (q+1) (mulL q (g0 :: g)) and
  D = |g| + 1 replaces acc by qmulN q (g0 :: g) acc A (step_val); it satisfies the value bound (vb_stepP, from vb_qmulT
  of Pnp3183 and the state code bound of Pnp3188). Along the natrec the state is (powN … j, (A, …)) (Pnp3138.pow_run),
  whose entries stay at most q and whose length stays at most D0 (Pnp3188), so powT o a ng p d e satisfies the value
  bound when |o|, D <= D0 and D0 + |A| + 1 <= N (vb_powT).
    * leT, step_val, vb_stepP, vb_powT.
  CIC dependence: none.
-/
import found.Pnp3188
namespace Found.Pnp3189
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp3001 (VB)
open Found.Pnp3002 (nb)
open Found.Pnp3005 (allB cL codeL allB_mono)
open Found.Pnp3006 (cP)
open Found.Pnp3055 (mapMd)
open Found.Pnp3057 (mulL)
open Found.Pnp3132 (qmulN)
open Found.Pnp3136 (qmulT den_qmulT)
open Found.Pnp3138 (powN SP stepP powT pow_run)
open Found.Pnp3159 (le3)
open Found.Pnp3169 (allB_mapMd len_mapMd)
open Found.Pnp3171 (cS)
open Found.Pnp3179 (cPP)
open Found.Pnp3183 (vb_qmulT)
open Found.Pnp3188 (allB_qmulN len_qmulN allB_powN len_powN cNN codeNN c3 code3 c4 code4 cSP codeSP)

theorem leT (a b : Nat) : b <= a + a + 2 + b := Nat.le_add_left b _

theorem leH (a b : Nat) : a <= a + a + 2 + b :=
  Nat.le_trans (Nat.le_add_right a a) (Nat.le_trans (Nat.le_add_right _ 2) (Nat.le_add_right _ b))

theorem len_NG (q g0 : Nat) (g : List Nat) : (mapMd (q + 1) (mulL q (g0 :: g))).length = g.length + 1 :=
  (len_mapMd (q + 1) _).trans (Found.Pnp3057.len_mulL q (g0 :: g))

section
variable {G : List Ty}

theorem step_val (r : Env G) (q g0 : Nat) (g acc A : List Nat) (j : Nat) :
    den (G := SP :: .nat :: G) stepP (Env.cons (t := SP)
      ((acc, (A, (mapMd (q + 1) (mulL q (g0 :: g)), (q + 1, g.length + 1)))) : Ty.D SP) (Env.cons (t := .nat) j r)) =
      ((qmulN q (g0 :: g) acc A, (A, (mapMd (q + 1) (mulL q (g0 :: g)), (q + 1, g.length + 1)))) : Ty.D SP) :=
  congrArg (fun z => ((z, (A, (mapMd (q + 1) (mulL q (g0 :: g)), (q + 1, g.length + 1)))) : Ty.D SP))
    (den_qmulT (G := SP :: .nat :: G) q g0 g (.fst (.var .z)) (.fst (.snd (.var .z))) (.fst (.snd (.snd (.var .z))))
      (.fst (.snd (.snd (.snd (.var .z))))) (.snd (.snd (.snd (.snd (.var .z)))))
      (Env.cons (t := SP) ((acc, (A, (mapMd (q + 1) (mulL q (g0 :: g)), (q + 1, g.length + 1)))) : Ty.D SP) (Env.cons (t := .nat) j r))
      rfl rfl rfl)

/-- **one power step satisfies the value bound.** -/
theorem vb_stepP (q g0 M N W : Nat) (g : List Nat) (h8 : 8 <= W) (h3 : 3 * (6 * M + 2) + 2 <= W)
    (hW : cL M N + cL M N + 2 + (6 * M + 2) <= W) (hP : cP M N <= W) (hPP : cPP M N <= W) (hS : cS M N <= W)
    (hSP : cSP M N <= W) (hAA : q + q * q <= M) (hq2 : q + q <= M) (hq1 : Nat.lt (q + 1) M)
    (hDM : g.length + 1 <= M) (hDN : g.length + 1 + 1 <= N)
    (r : Env G) (acc A : List Nat) (j : Nat) (hcB : allB q acc) (hAB : allB q A)
    (hN : acc.length + A.length + 1 <= N) :
    VB W stepP (Env.cons (t := SP) ((acc, (A, (mapMd (q + 1) (mulL q (g0 :: g)), (q + 1, g.length + 1)))) : Ty.D SP)
      (Env.cons (t := .nat) j r)) := by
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
  have hcN0 : acc.length <= N := Nat.le_trans (Nat.le_add_right acc.length A.length) (Nat.le_trans (Nat.le_succ _) hN)
  have hAN0 : A.length <= N := Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_succ _) hN)
  have hDM' : g.length + 1 <= M := hDM
  have v0 : VB W (G := SP :: .nat :: G) (.var .z) (Env.cons (t := SP)
      ((acc, (A, (mapMd (q + 1) (mulL q (g0 :: g)), (q + 1, g.length + 1)))) : Ty.D SP) (Env.cons (t := .nat) j r)) :=
    Nat.le_trans (codeSP M N acc A _ (q + 1) (g.length + 1) (allB_mono q M hqM _ hcB) hcN0 (allB_mono q M hqM _ hAB) hAN0
      (allB_mono q M hqM _ hNG) hNGN hP1M hDM') hSP
  have v1 : VB W (G := SP :: .nat :: G) (.snd (.var .z)) (Env.cons (t := SP)
      ((acc, (A, (mapMd (q + 1) (mulL q (g0 :: g)), (q + 1, g.length + 1)))) : Ty.D SP) (Env.cons (t := .nat) j r)) :=
    ⟨Nat.le_trans (code4 M N A _ (q + 1) (g.length + 1) (allB_mono q M hqM _ hAB) hAN0 (allB_mono q M hqM _ hNG) hNGN hP1M hDM') hc4, v0⟩
  have v2 : VB W (G := SP :: .nat :: G) (.snd (.snd (.var .z))) (Env.cons (t := SP)
      ((acc, (A, (mapMd (q + 1) (mulL q (g0 :: g)), (q + 1, g.length + 1)))) : Ty.D SP) (Env.cons (t := .nat) j r)) :=
    ⟨Nat.le_trans (code3 M N _ (q + 1) (g.length + 1) (allB_mono q M hqM _ hNG) hNGN hP1M hDM') hc3, v1⟩
  have v3 : VB W (G := SP :: .nat :: G) (.snd (.snd (.snd (.var .z)))) (Env.cons (t := SP)
      ((acc, (A, (mapMd (q + 1) (mulL q (g0 :: g)), (q + 1, g.length + 1)))) : Ty.D SP) (Env.cons (t := .nat) j r)) :=
    ⟨Nat.le_trans (codeNN M (q + 1) (g.length + 1) hP1M hDM') hcN, v2⟩
  have vQ := vb_qmulT q M N W (g.length + 1) h8 h3 hW hP hPP hS hAA hq2 hq1 (Nat.succ_le_succ (Nat.zero_le _)) hDN
    (G := SP :: .nat :: G) (.fst (.var .z)) (.fst (.snd (.var .z))) (.fst (.snd (.snd (.var .z))))
    (.fst (.snd (.snd (.snd (.var .z))))) (.snd (.snd (.snd (.snd (.var .z)))))
    (Env.cons (t := SP) ((acc, (A, (mapMd (q + 1) (mulL q (g0 :: g)), (q + 1, g.length + 1)))) : Ty.D SP) (Env.cons (t := .nat) j r))
    ⟨by exact hcl acc (allB_mono q M hqM _ hcB) hcN0, v0⟩ ⟨by exact hcl A (allB_mono q M hqM _ hAB) hAN0, v1⟩
    ⟨by exact hcl _ (allB_mono q M hqM _ hNG) hNGN, v2⟩ ⟨by exact nb M W hM (q + 1) hP1M, v3⟩ ⟨by exact nb M W hM (g.length + 1) hDM', v3⟩
    rfl rfl hcB hAB hNG hN hNGN
  refine ⟨?_, vQ, v1⟩
  refine Eq.mpr (congrArg (fun s : Ty.D SP => (cV (vc SP s)).length <= W) (step_val r q g0 g acc A j)) ?_
  exact Nat.le_trans (codeSP M N _ A _ (q + 1) (g.length + 1) (allB_mono q M hqM _ (allB_qmulN q g0 g acc A))
    (Nat.le_trans (len_qmulN q g0 g acc A) (Nat.le_trans (Nat.le_succ _) hDN))
    (allB_mono q M hqM _ hAB) hAN0 (allB_mono q M hqM _ hNG) hNGN hP1M hDM') hSP

end

end Found.Pnp3189

#print axioms Found.Pnp3189.leT
#print axioms Found.Pnp3189.leH
#print axioms Found.Pnp3189.len_NG
#print axioms Found.Pnp3189.step_val
#print axioms Found.Pnp3189.vb_stepP
