/-
  T330 piece 3644. found/Pnp3644 -- H67 route (i), UConv step u2e-3: the wrapper program and its run on every input.
  wrapP FC FT D: (1) copy the input (register 13) onto Tb and scan it with the counter step program FC (the round block
  of Pnp3582, frame blk_frame of Sn3413), so S holds the counter cnt |x| (Pnp3640); (2) call the test program FT on
  false :: S (callAtD of Pnp3580), so S holds tstC (cnt |x|) (Pnp3638); (3) pop S: empty means |x| is not a table
  length and the run stops at the end with register 16 empty; true means PowLen x; (4) then call D on the input itself
  (callX of Pnp3643), leaving its answer in register 16. wrap_run: on every input the program stops at its end inside
  itself within WB |x| steps, answers like D on tables, and answers false on every other input (so a promise decider
  whose yes set has only tables becomes a decider on every input).
    * lt28, bg, tst_len (bitv_le reused from Pnp3564), wE1, wE2, wEnd, wrapP, arithW, wlen, WB, wrap_run.
  Lean 4 core only, proofs by hand, no axioms.
-/
import found.Pnp3643
import found.Pnp3640
import found.Sn3413
import found.Pnp3585
import found.Pnp72
import found.Pnp3564

namespace Found.Pnp3644
set_option autoImplicit false
open Found.Pnp3 (PE pe)
open Found.Pnp20 (Ins Cfg upd)
open Found.Pnp21 (Runs runs_seq)
open Found.Pnp59 (inpR)
open Found.Pnp68 (Inside)
open Found.Owf4 (outBit)
open Found.Owf127 (maxR)
open Found.Owf129 (Sub sub_app_l sub_app_r)
open Found.Owf37 (dp)
open Found.Owf305 (bitv)
open Found.Pnp2507 (lg)
open Found.Pnp3352 (CompRMD)
open Found.Pnp3366 (bodyB)
open Found.Pnp3577 (callD)
open Found.Pnp3578 (eD)
open Found.Pnp3581 (exAD)
open Found.Pnp3582 (roundBlkD)
open Found.Pnp3580 (callAtD)
open Found.Pnp3623 (PowLen)
open Found.Pnp3636 (cnt)
open Found.Pnp3637 (stepC)
open Found.Pnp3638 (tstC refC)
open Found.Pnp3643 (callX)

theorem lt28 (a : Nat) (h : Nat.ble (a + 1) 28 = true) : a < 28 := Nat.le_of_ble_eq_true h

theorem bg (d c : Nat) (h : c < 28) : Nat.beq (d + 28) c = false :=
  Found.Pnp56.beq_gt _ c (Nat.lt_of_lt_of_le h (Nat.le_add_left 28 d))

theorem tst_len (v : List Bool) : (tstC v).length <= 1 := by
  show (Found.Pnp23.tr (bitv (Found.Owf1.beqL v (refC v)))).length <= 1
  rw [Found.Pnp23.tr_len]
  exact Found.Pnp3564.bitv_le _

def wE1 (FC : List Ins) : Nat := exAD 17 FC
def wE2 (FC FT : List Ins) : Nat := eD (wE1 FC) FT + 11
def wEnd (FC FT D : List Ins) : Nat := wE2 FC FT + 1 + 10 + D.length + 10 + (maxR D + 17 + 1)

/-- the wrapper: scan for the length, test it, and call D on tables only. -/
def wrapP (FC FT D : List Ins) : List Ins :=
  roundBlkD 0 13 26 27 28 20 21 22 23 24 25 FC ++ (callAtD (wE1 FC) 28 20 21 22 23 24 FT ++
  ([.pop 20 (wEnd FC FT D) (wEnd FC FT D) (wE2 FC FT + 1)] ++ callX (wE2 FC FT + 1) 28 13 21 22 16 D))

theorem arithW (a b c E1 E2 X : Nat) (ha : 0 + a = E1) (hb : E1 + b = E2) (hc : E2 + 1 + c = X) :
    a + (b + (1 + c)) = X := by
  rw [← hc, ← hb, ← ha]
  lib_nat

theorem wlen (FC FT D : List Ins) : (wrapP FC FT D).length = wEnd FC FT D := by
  have h1 : 0 + (roundBlkD 0 13 26 27 28 20 21 22 23 24 25 FC).length = wE1 FC :=
    Found.Pnp3585.len_roundBlk 0 13 26 27 28 20 21 22 23 24 25 0 FC
  have h2 : wE1 FC + (callAtD (wE1 FC) 28 20 21 22 23 24 FT).length = wE2 FC FT :=
    Found.Pnp3580.bodyLD_len _ (wE1 FC) 28 20 21 22 23 24 FT false
  have h3 := Found.Pnp3643.callX_len (wE2 FC FT + 1) 28 13 21 22 16 D
  unfold wrapP
  rw [Found.Pnp2467.len_app, Found.Pnp2467.len_app, Found.Pnp2467.len_app]
  exact arithW _ _ _ _ _ _ h1 h2 h3

/-- the step bound of the wrapper on an input of length n. -/
def WB (eC eT : PE) (KC KT KD : Nat) (Tf : Nat -> Nat) (n : Nat) : Nat :=
  (10 * n + 3 + ((bodyB (lg n + 1) (pe eC (lg n + 2)) (lg n + 1) KC + 2) * n + 1)) +
  (((3 * (lg n + 1) + 1) + (3 * (lg n + 1) + 1) + 1) + callD (lg n + 2) (pe eT (lg n + 2)) KT +
    ((3 * 1 + 1) + (3 * 1 + 1)) + 1) +
  1 + ((3 * n + 1) + (3 * n + 1) + callD n (Tf n) KD)

/-- **the wrapper decides on every input what D decides on tables.** -/
theorem wrap_run (FC FT D : List Ins) (eC eT : PE) (hC : CompRMD (fun _ => True) FC eC stepC)
    (hT : CompRMD (fun _ => True) FT eT (fun v => tstC (dp 1 v)))
    (Y No : List Bool -> Prop) (Tf : Nat -> Nat) (hYP : forall x, Y x -> PowLen x)
    (hD : forall x, PowLen x -> Exists fun N => Exists fun y : Nat -> List Bool =>
      N <= Tf x.length /\ Runs D N 0 (inpR x) D.length y /\ Inside D N (Cfg.mk 0 (inpR x)) /\
      (Y x -> outBit (y 16) = true) /\ (No x -> outBit (y 16) = false))
    (x : List Bool) :
    Exists fun N => Exists fun R : Nat -> List Bool =>
      N <= WB eC eT (maxR FC + 17) (maxR FT + 17) (maxR D + 17) Tf x.length /\
      Runs (wrapP FC FT D) N 0 (inpR x) (wrapP FC FT D).length R /\
      Inside (wrapP FC FT D) N (Cfg.mk 0 (inpR x)) /\
      (Y x -> outBit (R 16) = true) /\ (No x -> outBit (R 16) = false) := by
  -- the pieces of the program
  have hall : Sub (wrapP FC FT D) 0 (wrapP FC FT D) := by
    intro i ins h
    show Found.Pnp20.nthI (wrapP FC FT D) (0 + i) = some ins
    rw [Nat.zero_add]
    exact h
  have hs1 : Sub (wrapP FC FT D) 0 (roundBlkD 0 13 26 27 28 20 21 22 23 24 25 FC) := sub_app_l _ 0 _ _ hall
  have hr1 := sub_app_r _ 0 _ _ hall
  have e1 : 0 + (roundBlkD 0 13 26 27 28 20 21 22 23 24 25 FC).length = wE1 FC :=
    Found.Pnp3585.len_roundBlk 0 13 26 27 28 20 21 22 23 24 25 0 FC
  rw [e1] at hr1
  have hs2 : Sub (wrapP FC FT D) (wE1 FC) (callAtD (wE1 FC) 28 20 21 22 23 24 FT) := sub_app_l _ _ _ _ hr1
  have hr2 := sub_app_r _ _ _ _ hr1
  have e2 : wE1 FC + (callAtD (wE1 FC) 28 20 21 22 23 24 FT).length = wE2 FC FT :=
    Found.Pnp3580.bodyLD_len _ (wE1 FC) 28 20 21 22 23 24 FT false
  rw [e2] at hr2
  have hpop : Found.Pnp20.nthI (wrapP FC FT D) (wE2 FC FT) =
      some (.pop 20 (wEnd FC FT D) (wEnd FC FT D) (wE2 FC FT + 1)) := sub_app_l _ _ _ _ hr2 0 _ rfl
  have hs4 : Sub (wrapP FC FT D) (wE2 FC FT + 1) (callX (wE2 FC FT + 1) 28 13 21 22 16 D) := sub_app_r _ _ _ _ hr2
  -- (1) copy and scan
  have hm : forall j, j <= lg x.length + 1 -> pe eC (j + 1) <= pe eC (lg x.length + 2) :=
    fun j hj => Found.Pnp3.pe_mono _ _ (Nat.succ_le_succ hj) eC
  have hG : Found.Pnp3366.GoodF (fun _ => True) eC stepC (pe eC (lg x.length + 2)) (lg x.length + 1) (cnt 0)
      (inpR x 13) := by
    rw [Found.Pnp59.inpR_13]
    exact Found.Pnp3640.good_cnt eC _ x.length hm x 0 (Nat.le_of_eq (Nat.zero_add _))
  have ms : forall d, Found.Pnp2346.memN (d + 28) [13, 25, 26, 27] = false := by
    intro d
    show (Nat.beq (d + 28) 13 || (Nat.beq (d + 28) 25 || (Nat.beq (d + 28) 26 || (Nat.beq (d + 28) 27 || false)))) = false
    rw [bg d 13 (lt28 13 rfl), bg d 25 (lt28 25 rfl), bg d 26 (lt28 26 rfl), bg d 27 (lt28 27 rfl)]
    rfl
  have xs0 : forall d, inpR x (d + 28) = [] := by
    intro d
    show Found.Pnp20.selR (Nat.beq (d + 28) 13) x [] = []
    rw [bg d 13 (lt28 13 rfl)]
    rfl
  match Found.Sn3413.blk_frame (fun _ => True) FC eC stepC hC (wrapP FC FT D) 0 13 26 27 28 20 21 22 23 24 25
      (pe eC (lg x.length + 2)) (lg x.length + 1) hs1
      (lt28 20 rfl) (lt28 21 rfl) (lt28 22 rfl) (lt28 23 rfl) (lt28 24 rfl) (lt28 25 rfl)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ms rfl rfl rfl rfl rfl (lt28 13 rfl) (lt28 26 rfl) (lt28 27 rfl)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (cnt 0) (inpR x) hG rfl rfl rfl rfl rfl rfl rfl rfl xs0 with
  | ⟨n1, y, hn1, r1, yS, y13, _, y21, y22, y23, y24, ys, yk, _, _⟩ =>
  have hv : y 20 = cnt x.length := by
    rw [yS, Found.Pnp59.inpR_13]
    show Found.Pnp3366.foldS stepC (cnt 0) x = cnt x.length
    rw [Found.Pnp3640.fold_cnt x 0, Nat.zero_add]
  have y16 : y 16 = [] := (yk 16 (lt28 16 rfl) rfl rfl rfl rfl rfl rfl rfl).trans rfl
  have y13' : y 13 = x := y13.trans (Found.Pnp59.inpR_13 x)
  have hn1' : n1 <= 10 * x.length + 3 + ((bodyB (lg x.length + 1) (pe eC (lg x.length + 2)) (lg x.length + 1)
      (maxR FC + 17) + 2) * x.length + 1) := by
    rw [Found.Pnp59.inpR_13] at hn1
    exact hn1
  -- (2) the test call
  match Found.Pnp3580.callD_at (fun _ => True) FT eT (fun v => tstC (dp 1 v)) hT (wrapP FC FT D) (wE1 FC)
      28 20 21 22 23 24 hs2 (lt28 20 rfl) (lt28 21 rfl) (lt28 22 rfl) (lt28 23 rfl) (lt28 24 rfl)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (cnt x.length) True.intro y hv y21 y22 y23 y24 ys with
  | ⟨n2, R2, hn2, r2, h2S, h2T, h2C, _, _, h2s, h2k⟩ =>
  have hS2 : R2 20 = tstC (cnt x.length) := h2S.trans (congrArg tstC (Found.Pnp3637.dp0 (cnt x.length)))
  have R16 : R2 16 = [] := (h2k 16 (lt28 16 rfl) rfl rfl rfl rfl rfl).trans y16
  have R13 : R2 13 = x := (h2k 13 (lt28 13 rfl) rfl rfl rfl rfl rfl).trans y13'
  have hlv : (cnt x.length).length <= lg x.length + 1 := Found.Pnp3640.len_le x.length x.length (Nat.le_refl _)
  have hn2' : n2 <= ((3 * (lg x.length + 1) + 1) + (3 * (lg x.length + 1) + 1) + 1) +
      callD (lg x.length + 2) (pe eT (lg x.length + 2)) (maxR FT + 17) + ((3 * 1 + 1) + (3 * 1 + 1)) + 1 := by
    refine Nat.le_trans hn2 ?_
    have a1 := Found.Pnp3366.t3_mono _ _ hlv
    have a2 : (false :: cnt x.length).length <= lg x.length + 2 := Nat.succ_le_succ hlv
    have a3 := Found.Pnp3579.callD_mono _ _ _ _ (maxR FT + 17) a2 (Found.Pnp3.pe_mono _ _ a2 eT)
    have a4 := Found.Pnp3366.t3_mono _ _ (tst_len (dp 1 (false :: cnt x.length)))
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right a1 1) a3) a4) 1
  have r12 : Runs (wrapP FC FT D) (n1 + n2) 0 (inpR x) (wE2 FC FT) R2 :=
    runs_seq _ n1 n2 0 (wE1 FC) (wE2 FC FT) (inpR x) y R2 r1 r2
  -- (3) the branch
  cases hb : Found.Owf1.beqL (cnt x.length) (refC (cnt x.length)) with
  | false =>
    have hS0 : R2 20 = [] := by
      rw [hS2]
      show Found.Pnp23.tr (bitv (Found.Owf1.beqL (cnt x.length) (refC (cnt x.length)))) = []
      rw [hb]
      rfl
    have r3 := Found.Pnp70.run1_pop_nil _ _ 20 (wEnd FC FT D) (wEnd FC FT D) (wE2 FC FT + 1) hpop R2 hS0
    have r123 : Runs (wrapP FC FT D) (n1 + n2 + 1) 0 (inpR x) (wrapP FC FT D).length R2 := by
      rw [wlen]
      exact runs_seq _ _ 1 0 _ _ (inpR x) R2 R2 r12 r3
    match Found.Pnp72.runs_first _ _ _ _ r123 with
    | ⟨N', hN', rN, iN⟩ =>
      refine ⟨N', R2, ?_, rN, iN, ?_, ?_⟩
      · refine Nat.le_trans hN' (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add hn1' hn2') 1) ?_)
        exact Nat.le_add_right _ _
      · intro hY
        have t := Found.Pnp3638.pl_tst x (hYP x hY)
        rw [← hS2, hS0] at t
        exact nomatch t
      · intro _
        rw [R16]
        rfl
  | true =>
    have hS1 : R2 20 = true :: [] := by
      rw [hS2]
      show Found.Pnp23.tr (bitv (Found.Owf1.beqL (cnt x.length) (refC (cnt x.length)))) = [true]
      rw [hb]
      rfl
    have hPL : PowLen x := Found.Pnp3638.tst_pl x (hS2.symm.trans hS1)
    have r3 := Found.Pnp70.run1_pop_cons _ _ 20 (wEnd FC FT D) (wEnd FC FT D) (wE2 FC FT + 1) hpop R2 true [] hS1
    match hD x hPL with
    | ⟨Nd, yd, hNd, hrd, hid, hYd, hNod⟩ =>
    have u13 : upd R2 20 [] 13 = x := (Found.Pnp20.upd_other R2 20 13 [] rfl).trans R13
    have u21 : upd R2 20 [] 21 = [] := (Found.Pnp20.upd_other R2 20 21 [] rfl).trans h2T
    have u22 : upd R2 20 [] 22 = [] := (Found.Pnp20.upd_other R2 20 22 [] rfl).trans h2C
    have u16 : upd R2 20 [] 16 = [] := (Found.Pnp20.upd_other R2 20 16 [] rfl).trans R16
    have us : forall d, upd R2 20 [] (d + 28) = [] := fun d =>
      (Found.Pnp20.upd_other R2 20 (d + 28) [] (bg d 20 (lt28 20 rfl))).trans (h2s d)
    match Found.Pnp3643.callX_run D x Nd (Tf x.length) yd hNd hrd hid (wrapP FC FT D) (wE2 FC FT + 1) 28 13 21 22 16
        hs4 (lt28 13 rfl) (lt28 21 rfl) (lt28 22 rfl) (lt28 16 rfl) rfl rfl rfl rfl rfl rfl (upd R2 20 []) u13 u21 u22
        u16 us with
    | ⟨n4, R', hn4, r4, hU', _, _, _, _⟩ =>
    have r1234 : Runs (wrapP FC FT D) (n1 + n2 + 1 + n4) 0 (inpR x) (wrapP FC FT D).length R' := by
      rw [wlen]
      exact runs_seq _ _ n4 0 (wE2 FC FT + 1) _ (inpR x) _ R' (runs_seq _ _ 1 0 _ _ (inpR x) R2 _ r12 r3) r4
    match Found.Pnp72.runs_first _ _ _ _ r1234 with
    | ⟨N', hN', rN, iN⟩ =>
      refine ⟨N', R', Nat.le_trans hN' (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add hn1' hn2') 1) hn4), rN, iN,
        ?_, ?_⟩
      · intro hY
        rw [hU']
        exact hYd hY
      · intro hN
        rw [hU']
        exact hNod hN

end Found.Pnp3644

#print axioms Found.Pnp3644.lt28
#print axioms Found.Pnp3644.bg
#print axioms Found.Pnp3644.tst_len
#print axioms Found.Pnp3644.arithW
#print axioms Found.Pnp3644.wlen
#print axioms Found.Pnp3644.wrap_run
