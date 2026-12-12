/-
  T330 piece 613. found/Pnp613 -- a while loop of a clocked block that stops on a flag bit
  (route W, algorithmic side: running a step function as many times as the computation needs,
  not a number of times given in unary).

  IterW Q I is the iteration stage Owf215.IterO with its loop head changed: instead of popping a
  unary counter it pops the last bit of the state (register 1 holds the state reversed). On a 1
  it runs one clocked round of the block on the state without that bit, on a 0 or an empty state
  it leaves. With hF z = stepI Q I n (dl z) (dl drops the last bit):
    * it_roundW: one round, from ist (x ++ [true]) to ist (stepI x), within itB steps;
    * it_loopW: K rounds within K * itB steps while the flag is 1;
    * it_resW: on enc (1^n) (enc [] z) the stage returns dl (iterL hF K z) as soon as the flag
      of the K-th iterate is 0 and the earlier ones are 1, at fuel itTW, linear in K.
    * IterW, PartsW, partsW, revApp_snoc, dl, lb, dl_snoc, lb_snoc, snoc_dl, snoc_dl0, dl_len, hF, iterW_len, itTW.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf215

namespace Found.Pnp613

open Found.Pnp3 (PE pe)
open Found.Pnp20 (Ins upd selR nthI revApp upd_same upd_other move)
open Found.Pnp21 (Frag Runs runs_seq shift)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc dbl)
open Found.Pnp56 (beq_lt beq_gt beq_add_r)
open Found.Pnp59 (inpR inpR_13)
open Found.Pnp67 (relocP)
open Found.Pnp70 (run1_jmp run1_pop_nil run1_pop_cons)
open Found.Owf4 (resRM)
open Found.Owf125 (rev_rev res_of_runs app_nil')
open Found.Owf127 (maxR)
open Found.Owf129 (Sub sub_app_l sub_app_r sub_frag)
open Found.Owf133 (pushI pushL loopF costL loop_run dup_val loopF_r loopF_other cost_le revDbl_eq dbl_val)
open Found.Owf134 (loopP lpAt_of)
open Found.Owf137 (inp_other revApp_tr)
open Found.Owf140 (uo_X uo_S uo_o enc_len)
open Found.Owf147 (len_revApp_nil tr_len)
open Found.Owf148 (mvR unR)
open Found.Owf162 (blkF blkF_len)
open Found.Owf165 (DB0 DB1 P33 p33_val p33_other)
open Found.Owf169 (clrA clrA_len rng rng_len)
open Found.Owf170 (optL e1 callB call_out)
open Found.Owf173 (tr_ones)
open Found.Owf215 (iterL stepI ist ist_of ist_at DN0 DN1 DC0 DC1 hH oB oE oA itB lenI_app callB_mono runs_zero beq20)

theorem revApp_snoc (x : List Bool) (b : Bool) : revApp (x ++ [b]) [] = b :: revApp x [] :=
  Found.Owf134.revApp_app x [b] []

def IterW (Q : PE) (I : List Ins) : List Ins :=
  (Found.Pnp71.unencP 13 2).map (shift 0) ++ ((Found.Pnp71.unencP 13 4).map (shift 7) ++
  ((move 13 1).map (shift 14) ++ ((Found.Pnp36.comp 6 2 Q 3 20).map (shift 19) ++
  ([Ins.pop 1 (oA Q I + 6) (oA Q I + 6) (hH Q + 1)] ++ ((loopP 2 DN0 DN1).map (shift (hH Q + 1)) ++
  ((move 5 2).map (shift (hH Q + 8)) ++ (pushI P33 ++ ((loopP 1 DB0 DB1).map (shift (hH Q + 15)) ++
  ((loopP 3 DC0 DC1).map (shift (hH Q + 22)) ++ ((move 6 3).map (shift (hH Q + 29)) ++
  (blkF (oB Q) 11 (relocP 20 I).length (oE Q I + 10) 0 (relocP 20 I) ++
  ((move 36 12).map (shift (oE Q I)) ++ ((move 12 14).map (shift (oE Q I + 5)) ++
  (clrA (oE Q I + 10) (11 :: rng 20 (maxR I + 17)) ++ ((move 14 1).map (shift (oA Q I)) ++
  ([Ins.jmp (hH Q)] ++ (move 1 16).map (shift (oA Q I + 6))))))))))))))))))
structure PartsW (Q : PE) (I : List Ins) : Prop where
  p0 : Frag (IterW Q I) 0 (Found.Pnp71.unencP 13 2)
  p7 : Frag (IterW Q I) 7 (Found.Pnp71.unencP 13 4)
  p14 : Frag (IterW Q I) 14 (move 13 1)
  p19 : Frag (IterW Q I) 19 (Found.Pnp36.comp 6 2 Q 3 20)
  pH : nthI (IterW Q I) (hH Q) = some (Ins.pop 1 (oA Q I + 6) (oA Q I + 6) (hH Q + 1))
  pH1 : Sub (IterW Q I) (hH Q + 1) ((loopP 2 DN0 DN1).map (shift (hH Q + 1)))
  pH8 : Frag (IterW Q I) (hH Q + 8) (move 5 2)
  pH13 : Sub (IterW Q I) (hH Q + 13) (pushI P33)
  pH15 : Sub (IterW Q I) (hH Q + 15) ((loopP 1 DB0 DB1).map (shift (hH Q + 15)))
  pH22 : Sub (IterW Q I) (hH Q + 22) ((loopP 3 DC0 DC1).map (shift (hH Q + 22)))
  pH29 : Frag (IterW Q I) (hH Q + 29) (move 6 3)
  pB : Sub (IterW Q I) (oB Q) (blkF (oB Q) 11 (relocP 20 I).length (oE Q I + 10) 0 (relocP 20 I))
  pE : Frag (IterW Q I) (oE Q I) (move 36 12)
  pE5 : Frag (IterW Q I) (oE Q I + 5) (move 12 14)
  pC : Sub (IterW Q I) (oE Q I + 10) (clrA (oE Q I + 10) (11 :: rng 20 (maxR I + 17)))
  pA : Frag (IterW Q I) (oA Q I) (move 14 1)
  pA5 : nthI (IterW Q I) (oA Q I + 5) = some (Ins.jmp (hH Q))
  pX : Frag (IterW Q I) (oA Q I + 6) (move 1 16)
  len : (IterW Q I).length = oA Q I + 6 + 5

set_option maxHeartbeats 0 in
theorem partsW (Q : PE) (I : List Ins) : PartsW Q I := by
  let prog := IterW Q I
  have h0 : Sub prog 0 prog := fun i ins hi => by rw [Nat.zero_add]; exact hi
  have s0 := sub_app_l _ _ _ _ h0
  have r0 := sub_app_r _ _ _ _ h0
  have s1 := sub_app_l _ _ _ _ r0
  have r1 := sub_app_r _ _ _ _ r0
  have s2 := sub_app_l _ _ _ _ r1
  have r2 := sub_app_r _ _ _ _ r1
  have s3 : Sub prog 19 ((Found.Pnp36.comp 6 2 Q 3 20).map (shift 19)) := sub_app_l _ _ _ _ r2
  have r3 := sub_app_r _ _ _ _ r2
  rw [Found.Owf130.map_len (shift 19) (Found.Pnp36.comp 6 2 Q 3 20)] at r3
  have s4 : Sub prog (hH Q) [Ins.pop 1 (oA Q I + 6) (oA Q I + 6) (hH Q + 1)] := sub_app_l _ _ _ _ r3
  have r4 := sub_app_r _ _ _ _ r3
  have s5 : Sub prog (hH Q + 1) ((loopP 2 DN0 DN1).map (shift (hH Q + 1))) := sub_app_l _ _ _ _ r4
  have r5 := sub_app_r _ _ _ _ r4
  have s6 : Sub prog (hH Q + 8) ((move 5 2).map (shift (hH Q + 8))) := sub_app_l _ _ _ _ r5
  have r6 := sub_app_r _ _ _ _ r5
  have s7 : Sub prog (hH Q + 13) (pushI P33) := sub_app_l _ _ _ _ r6
  have r7 := sub_app_r _ _ _ _ r6
  have s8 : Sub prog (hH Q + 15) ((loopP 1 DB0 DB1).map (shift (hH Q + 15))) := sub_app_l _ _ _ _ r7
  have r8 := sub_app_r _ _ _ _ r7
  have s9 : Sub prog (hH Q + 22) ((loopP 3 DC0 DC1).map (shift (hH Q + 22))) := sub_app_l _ _ _ _ r8
  have r9 := sub_app_r _ _ _ _ r8
  have s10 : Sub prog (hH Q + 29) ((move 6 3).map (shift (hH Q + 29))) := sub_app_l _ _ _ _ r9
  have r10 := sub_app_r _ _ _ _ r9
  have s11 : Sub prog (oB Q) (blkF (oB Q) 11 (relocP 20 I).length (oE Q I + 10) 0 (relocP 20 I)) :=
    sub_app_l _ _ _ _ r10
  have r11 := sub_app_r _ _ _ _ r10
  rw [blkF_len] at r11
  have s12 : Sub prog (oE Q I) ((move 36 12).map (shift (oE Q I))) := sub_app_l _ _ _ _ r11
  have r12 := sub_app_r _ _ _ _ r11
  have s13 : Sub prog (oE Q I + 5) ((move 12 14).map (shift (oE Q I + 5))) := sub_app_l _ _ _ _ r12
  have r13 := sub_app_r _ _ _ _ r12
  have s14 : Sub prog (oE Q I + 10) (clrA (oE Q I + 10) (11 :: rng 20 (maxR I + 17))) := sub_app_l _ _ _ _ r13
  have r14 := sub_app_r _ _ _ _ r13
  rw [clrA_len] at r14
  have e14 : (11 :: rng 20 (maxR I + 17)).length = maxR I + 17 + 1 := congrArg Nat.succ (rng_len 20 _)
  rw [e14] at r14
  have s15 : Sub prog (oA Q I) ((move 14 1).map (shift (oA Q I))) := sub_app_l _ _ _ _ r14
  have r15 := sub_app_r _ _ _ _ r14
  have s16 : Sub prog (oA Q I + 5) [Ins.jmp (hH Q)] := sub_app_l _ _ _ _ r15
  have s17 : Sub prog (oA Q I + 6) ((move 1 16).map (shift (oA Q I + 6))) := sub_app_r _ _ _ _ r15
  refine PartsW.mk (sub_frag _ _ _ s0) (sub_frag _ _ _ s1) (sub_frag _ _ _ s2) (sub_frag _ _ _ s3) (s4 0 _ rfl)
    s5 (sub_frag _ _ _ s6) s7 s8 s9 (sub_frag _ _ _ s10) s11 (sub_frag _ _ _ s12) (sub_frag _ _ _ s13) s14
    (sub_frag _ _ _ s15) (s16 0 _ rfl) (sub_frag _ _ _ s17) ?_
  show (List.map (shift 0) (Found.Pnp71.unencP 13 2) ++ _).length = _
  repeat rw [lenI_app]
  repeat rw [Found.Owf130.map_len]
  rw [blkF_len, clrA_len, e14]
  show 7 + (7 + (5 + ((Found.Pnp36.comp 6 2 Q 3 20).length + (1 + (7 + (5 + (2 + (7 + (7 + (5 +
    ((relocP 20 I).length + (relocP 20 I).length + 2 + (5 + (5 + ((maxR I + 17 + 1) + (5 + (1 + 5)))))))))))))))) =
    19 + (Found.Pnp36.comp 6 2 Q 3 20).length + 34 + ((relocP 20 I).length + (relocP 20 I).length) + 2 + 10 +
      (maxR I + 17 + 1) + 6 + 5
  generalize (Found.Pnp36.comp 6 2 Q 3 20).length = A
  generalize (relocP 20 I).length = B
  generalize maxR I = C
  lib_nat

/-- One round of the loop. -/
theorem it_roundW (Q : PE) (I : List Ins) (P : PartsW Q I) (n W : Nat)
    (x : List Bool) (hx : x.length <= W) (R : Nat -> List Bool) (hR : forall i, R i = ist (x ++ [true]) n (pe Q n) 0 i) :
    Exists fun N => Exists fun y => N <= itB n (pe Q n) W (maxR I + 17) /\
      Runs (IterW Q I) N (hH Q) R (hH Q) y /\ forall i, y i = ist (stepI Q I n x) n (pe Q n) 0 i := by
  let m := pe Q n
  let prog := IterW Q I
  have Rz : forall i, Nat.beq i 1 = false -> Nat.beq i 2 = false -> Nat.beq i 3 = false -> Nat.beq i 4 = false ->
      R i = [] := fun i a b c d => (hR i).trans (ist_at (x ++ [true]) n m 0 i a b c d)
  have h1 : R 1 = true :: revApp x [] := (hR 1).trans (revApp_snoc x true)
  have s0 := run1_pop_cons prog (hH Q) 1 (oA Q I + 6) (oA Q I + 6) (hH Q + 1) P.pH R true (revApp x []) h1
  let R1 := upd R 1 (revApp x [])
  have k1 : forall i, Nat.beq i 1 = false -> R1 i = R i := fun i h => upd_other R 1 i _ h
  -- two copies of 1^n
  have l2 := loop_run prog (hH Q + 1) 2 DN0 DN1 (lpAt_of prog _ 2 DN0 DN1 P.pH1)
    (And.intro rfl (And.intro rfl True.intro)) (And.intro rfl (And.intro rfl True.intro)) (tr n) R1
    ((k1 2 rfl).trans (hR 2))
  let R2 := loopF 2 DN0 DN1 (tr n) R1
  have dv2 := dup_val 2 33 5 rfl rfl rfl (tr n) R1
  have k2 : forall i, Nat.beq i 2 = false -> Nat.beq i 33 = false -> Nat.beq i 5 = false -> R2 i = R1 i :=
    fun i a b c => loopF_other 2 DN0 DN1 i a (And.intro b (And.intro c True.intro)) (And.intro b (And.intro c True.intro)) _ R1
  have r2_2 : R2 2 = [] := loopF_r 2 DN0 DN1 (And.intro rfl (And.intro rfl True.intro))
    (And.intro rfl (And.intro rfl True.intro)) (tr n) R1 ((k1 2 rfl).trans (hR 2))
  have r2_33 : R2 33 = tr n := dv2.1.trans ((congrArg (revApp (tr n)) ((k1 33 rfl).trans (Rz 33 rfl rfl rfl rfl))).trans (revApp_tr n))
  have r2_5 : R2 5 = tr n := dv2.2.trans ((congrArg (revApp (tr n)) ((k1 5 rfl).trans (Rz 5 rfl rfl rfl rfl))).trans (revApp_tr n))
  have ⟨R3, h3⟩ := mvR prog (hH Q + 8) 5 2 P.pH8 rfl (tr n) R2 r2_5 r2_2
  have k3 : forall i, Nat.beq i 5 = false -> Nat.beq i 2 = false -> R3 i = R2 i := h3.2.2.2
  -- two marks, then the doubled x
  have p4 := Found.Owf133.pushes_run prog P33 (hH Q + 13) R3 P.pH13
  let R4 := pushL P33 R3
  have r4_33 : R4 33 = true :: true :: tr n := (p33_val R3).trans (congrArg (fun l => true :: true :: l)
    ((k3 33 rfl rfl).trans r2_33))
  have r4_1 : R4 1 = revApp x [] := (p33_other R3 1 rfl).trans ((k3 1 rfl rfl).trans ((k2 1 rfl rfl rfl).trans
    (upd_same R 1 _)))
  have l5 := loop_run prog (hH Q + 15) 1 DB0 DB1 (lpAt_of prog _ 1 DB0 DB1 P.pH15)
    (And.intro rfl (And.intro rfl True.intro)) (And.intro rfl (And.intro rfl True.intro)) (revApp x []) R4 r4_1
  let R5 := loopF 1 DB0 DB1 (revApp x []) R4
  have k5 : forall i, Nat.beq i 1 = false -> Nat.beq i 33 = false -> R5 i = R4 i :=
    fun i a b => loopF_other 1 DB0 DB1 i a (And.intro b (And.intro b True.intro)) (And.intro b (And.intro b True.intro)) _ R4
  have r5_1 : R5 1 = [] := loopF_r 1 DB0 DB1 (And.intro rfl (And.intro rfl True.intro))
    (And.intro rfl (And.intro rfl True.intro)) (revApp x []) R4 r4_1
  have r5_33 : R5 33 = enc x (tr n) := by
    show loopF 1 [(33, false), (33, false)] [(33, true), (33, false)] (revApp x []) R4 33 = dbl x ++ true :: true :: tr n
    rw [dbl_val 1 33 rfl (revApp x []) R4, revDbl_eq, r4_33]
  -- the counter on 11, a copy back on 3
  have r5_3 : R5 3 = tr m := (k5 3 rfl rfl).trans ((p33_other R3 3 rfl).trans ((k3 3 rfl rfl).trans
    ((k2 3 rfl rfl rfl).trans ((k1 3 rfl).trans (hR 3)))))
  have z5 : forall i, Nat.beq i 1 = false -> Nat.beq i 2 = false -> Nat.beq i 3 = false -> Nat.beq i 4 = false ->
      Nat.beq i 5 = false -> Nat.beq i 33 = false -> R5 i = [] := fun i a b c d e f =>
    (k5 i a f).trans ((p33_other R3 i f).trans ((k3 i e b).trans ((k2 i b f e).trans ((k1 i a).trans (Rz i a b c d)))))
  have l6 := loop_run prog (hH Q + 22) 3 DC0 DC1 (lpAt_of prog _ 3 DC0 DC1 P.pH22)
    (And.intro rfl (And.intro rfl True.intro)) (And.intro rfl (And.intro rfl True.intro)) (tr m) R5 r5_3
  let R6 := loopF 3 DC0 DC1 (tr m) R5
  have dv6 := dup_val 3 11 6 rfl rfl rfl (tr m) R5
  have k6 : forall i, Nat.beq i 3 = false -> Nat.beq i 11 = false -> Nat.beq i 6 = false -> R6 i = R5 i :=
    fun i a b c => loopF_other 3 DC0 DC1 i a (And.intro b (And.intro c True.intro)) (And.intro b (And.intro c True.intro)) _ R5
  have r6_3 : R6 3 = [] := loopF_r 3 DC0 DC1 (And.intro rfl (And.intro rfl True.intro))
    (And.intro rfl (And.intro rfl True.intro)) (tr m) R5 r5_3
  have r6_11 : R6 11 = tr m := dv6.1.trans ((congrArg (revApp (tr m)) (z5 11 rfl rfl rfl rfl rfl rfl)).trans (revApp_tr m))
  have r6_6 : R6 6 = tr m := dv6.2.trans ((congrArg (revApp (tr m)) (z5 6 rfl rfl rfl rfl rfl rfl)).trans (revApp_tr m))
  have ⟨R7, h7⟩ := mvR prog (hH Q + 29) 6 3 P.pH29 rfl (tr m) R6 r6_6 r6_3
  have k7 : forall i, Nat.beq i 6 = false -> Nat.beq i 3 = false -> R7 i = R6 i := h7.2.2.2
  -- the call
  have hR7 : forall i, R7 (i + 20) = inpR (enc x (tr n)) i := by
    intro i
    have b6 : Nat.beq (i + 20) 6 = false := beq_gt _ 6 (Nat.lt_of_lt_of_le (Nat.le_add_left 7 13) (Nat.le_add_left 20 i))
    have b3 : Nat.beq (i + 20) 3 = false := beq_gt _ 3 (Nat.lt_of_lt_of_le (Nat.le_add_left 4 16) (Nat.le_add_left 20 i))
    have b11 : Nat.beq (i + 20) 11 = false := beq_gt _ 11 (Nat.lt_of_lt_of_le (Nat.le_add_left 12 8) (Nat.le_add_left 20 i))
    cases e : Nat.beq i 13 with
    | true =>
      rw [Found.Pnp2.beq_eq i 13 e]
      exact ((k7 33 rfl rfl).trans ((k6 33 rfl rfl rfl).trans r5_33)).trans (inpR_13 _).symm
    | false =>
      have b33 : Nat.beq (i + 20) 33 = false := (beq_add_r i 13 20).trans e
      have b1 : Nat.beq (i + 20) 1 = false := beq_gt _ 1 (Nat.lt_of_lt_of_le (Nat.le_add_left 2 18) (Nat.le_add_left 20 i))
      have b2 : Nat.beq (i + 20) 2 = false := beq_gt _ 2 (Nat.lt_of_lt_of_le (Nat.le_add_left 3 17) (Nat.le_add_left 20 i))
      have b4 : Nat.beq (i + 20) 4 = false := beq_gt _ 4 (Nat.lt_of_lt_of_le (Nat.le_add_left 5 15) (Nat.le_add_left 20 i))
      have b5 : Nat.beq (i + 20) 5 = false := beq_gt _ 5 (Nat.lt_of_lt_of_le (Nat.le_add_left 6 14) (Nat.le_add_left 20 i))
      rw [k7 _ b6 b3, k6 _ b3 b11 b6, z5 _ b1 b2 b3 b4 b5 b33, inp_other _ i e]
  have hC : R7 11 = Found.Owf126.onesC m := ((k7 11 rfl rfl).trans r6_11).trans (tr_ones m)
  have hT : R7 12 = [] := (k7 12 rfl rfl).trans ((k6 12 rfl rfl rfl).trans (z5 12 rfl rfl rfl rfl rfl rfl))
  have hU : R7 14 = [] := (k7 14 rfl rfl).trans ((k6 14 rfl rfl rfl).trans (z5 14 rfl rfl rfl rfl rfl rfl))
  have ⟨N8, R8, h8⟩ := call_out prog (oB Q) 11 20 12 14 I (Nat.le_add_left 12 8) (Nat.le_add_left 13 7)
    (Nat.le_add_left 15 5) rfl rfl rfl P.pB P.pE P.pE5 P.pC m (enc x (tr n)) R7 hR7 hC hT hU
  have k8 : forall i, i < 20 -> Nat.beq i 11 = false -> Nat.beq i 14 = false -> R8 i = R7 i := h8.2.2.2.2.2
  have r8_1 : R8 1 = [] := (k8 1 (Nat.le_add_left 2 18) rfl rfl).trans ((k7 1 rfl rfl).trans ((k6 1 rfl rfl rfl).trans r5_1))
  have ⟨R9, h9⟩ := mvR prog (oA Q I) 14 1 P.pA rfl (stepI Q I n x) R8 h8.2.2.1 r8_1
  have j10 := run1_jmp prog (oA Q I + 5) (hH Q) P.pA5 R9
  have all := runs_seq prog _ _ _ _ _ R R9 R9 (runs_seq prog _ _ _ _ _ R R8 R9 (runs_seq prog _ _ _ _ _ R R7 R8
    (runs_seq prog _ _ _ _ _ R R6 R7 (runs_seq prog _ _ _ _ _ R R5 R6 (runs_seq prog _ _ _ _ _ R R4 R5
    (runs_seq prog _ _ _ _ _ R R3 R4 (runs_seq prog _ _ _ _ _ R R2 R3 (runs_seq prog _ _ _ _ _ R R1 R2 s0 l2)
    h3.1) p4) l5) l6) h7.1) h8.2.1) h9.1) j10
  refine Exists.intro _ (Exists.intro R9 (And.intro ?_ (And.intro all ?_)))
  · have c2 := cost_le DN0 DN1 2 (Nat.le_refl 2) (Nat.le_refl 2) (tr n)
    have c5 := cost_le DB0 DB1 2 (Nat.le_refl 2) (Nat.le_refl 2) (revApp x [])
    have c6 := cost_le DC0 DC1 2 (Nat.le_refl 2) (Nat.le_refl 2) (tr m)
    rw [tr_len] at c2 c6
    rw [len_revApp_nil] at c5
    have hy : (enc x (tr n)).length <= W + W + 2 + n := by
      rw [enc_len, tr_len]
      exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add hx hx) 2) n
    have hs : (stepI Q I n x).length <= m := Found.Owf186.olen I m _
    rw [tr_len, tr_len]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.le_refl 1) c2) (Nat.le_refl _)) (Nat.le_refl 2))
      (Nat.le_trans c5 (Nat.add_le_add_right (Nat.mul_le_mul_right _ hx) 1))) c6) (Nat.le_refl _))
      (Nat.le_trans h8.1 (callB_mono _ _ m _ hy)))
      (Nat.add_le_add_right (Nat.mul_le_mul_left 3 hs) 1)) (Nat.le_refl 1)
  · refine ist_of R9 _ n m 0 h9.2.1 ?_ ?_ ?_ ?_
    · exact (h9.2.2.2 2 rfl rfl).trans ((k8 2 (Nat.le_add_left 3 17) rfl rfl).trans ((k7 2 rfl rfl).trans
        ((k6 2 rfl rfl rfl).trans ((k5 2 rfl rfl).trans ((p33_other R3 2 rfl).trans (h3.2.1.trans (revApp_tr n)))))))
    · exact (h9.2.2.2 3 rfl rfl).trans ((k8 3 (Nat.le_add_left 4 16) rfl rfl).trans (h7.2.1.trans (revApp_tr m)))
    · exact (h9.2.2.2 4 rfl rfl).trans ((k8 4 (Nat.le_add_left 5 15) rfl rfl).trans ((k7 4 rfl rfl).trans
        ((k6 4 rfl rfl rfl).trans ((k5 4 rfl rfl).trans ((p33_other R3 4 rfl).trans ((k3 4 rfl rfl).trans
        ((k2 4 rfl rfl rfl).trans ((k1 4 rfl).trans (hR 4)))))))))
    · intro i a b c d
      cases e14 : Nat.beq i 14 with
      | true => rw [Found.Pnp2.beq_eq i 14 e14]; exact h9.2.2.1
      | false =>
        rw [h9.2.2.2 i e14 a]
        cases Nat.lt_or_ge i 20 with
        | inr hge =>
          have ⟨dd, hd⟩ := Found.Owf10.exists_add 20 i hge
          rw [← hd, Nat.add_comm 20 dd]
          exact h8.2.2.2.1 dd
        | inl hlt =>
          cases e11 : Nat.beq i 11 with
          | true => rw [Found.Pnp2.beq_eq i 11 e11]; exact h8.2.2.2.2.1
          | false =>
            rw [k8 i hlt e11 e14]
            cases e6 : Nat.beq i 6 with
            | true => rw [Found.Pnp2.beq_eq i 6 e6]; exact h7.2.2.1
            | false =>
              rw [k7 i e6 c, k6 i c e11 e6]
              cases e5 : Nat.beq i 5 with
              | true =>
                rw [Found.Pnp2.beq_eq i 5 e5]
                exact (k5 5 rfl rfl).trans ((p33_other R3 5 rfl).trans h3.2.2.1)
              | false => exact z5 i a b c d e5 (beq20 i 33 hlt (Nat.le_add_left 20 13))

/-- Drop the last bit; the last bit (false on the empty list). -/
def dl : List Bool -> List Bool
  | [] => []
  | [_] => []
  | a :: b :: l => a :: dl (b :: l)

def lb : List Bool -> Bool
  | [] => false
  | [a] => a
  | _ :: b :: l => lb (b :: l)

theorem dl_snoc (b : Bool) : forall x : List Bool, dl (x ++ [b]) = x
  | [] => rfl
  | [_] => rfl
  | a :: c :: l => congrArg (List.cons a) (dl_snoc b (c :: l))

theorem lb_snoc (b : Bool) : forall x : List Bool, lb (x ++ [b]) = b
  | [] => rfl
  | [_] => rfl
  | _ :: c :: l => lb_snoc b (c :: l)

/-- A list with last bit 1 is its first part followed by 1. -/
theorem snoc_dl : forall z : List Bool, lb z = true -> z = dl z ++ [true]
  | [], h => by
    have h' : false = true := h
    cases h'
  | [a], h => by
    show [a] = [] ++ [true]
    have e : a = true := h
    rw [e]
    rfl
  | a :: c :: l, h => congrArg (List.cons a) (snoc_dl (c :: l) h)

/-- With last bit 0 (or empty), the list is its first part followed by 0, or empty. -/
theorem snoc_dl0 : forall z : List Bool, lb z = false -> z = [] \/ z = dl z ++ [false]
  | [], _ => Or.inl rfl
  | [a], h => by
    have e : a = false := h
    rw [e]
    exact Or.inr rfl
  | a :: c :: l, h => by
    cases snoc_dl0 (c :: l) h with
    | inl e => cases e
    | inr e => exact Or.inr (congrArg (List.cons a) e)

theorem dl_len' : forall (W' : Nat) (z : List Bool), z.length <= W' + 1 -> (dl z).length <= W'
  | _, [], _ => Nat.zero_le _
  | _, [_], _ => Nat.zero_le _
  | 0, _ :: _ :: _, h => absurd (Nat.le_of_succ_le_succ h) (Nat.not_succ_le_zero _)
  | W' + 1, _ :: c :: l, h => Nat.succ_le_succ (dl_len' W' (c :: l) (Nat.le_of_succ_le_succ h))

theorem dl_len {W' : Nat} (z : List Bool) (h : z.length <= W' + 1) : (dl z).length <= W' := dl_len' W' z h

/-- One round on the state without its last bit. -/
def hF (Q : PE) (I : List Ins) (n : Nat) (z : List Bool) : List Bool := stepI Q I n (dl z)

/-- K rounds while the flag is 1. -/
theorem it_loopW (Q : PE) (I : List Ins) (P : PartsW Q I) (n W : Nat) (hmW : pe Q n <= W) :
    forall (K : Nat) (z : List Bool) (R : Nat -> List Bool), (forall i, R i = ist z n (pe Q n) 0 i) ->
      z.length <= W + 1 -> (forall j, j < K -> lb (iterL (hF Q I n) j z) = true) ->
      Exists fun N => Exists fun y => N <= K * itB n (pe Q n) W (maxR I + 17) /\
      Runs (IterW Q I) N (hH Q) R (hH Q) y /\ forall i, y i = ist (iterL (hF Q I n) K z) n (pe Q n) 0 i
  | 0, _, R, hR, _, _ => Exists.intro 0 (Exists.intro R (And.intro (Nat.zero_le _) (And.intro (runs_zero _ _ R) hR)))
  | K + 1, z, R, hR, hz, hf => by
    have ez := snoc_dl z (hf 0 (Nat.succ_pos K))
    have hR' : forall i, R i = ist (dl z ++ [true]) n (pe Q n) 0 i := fun i => by rw [← ez]; exact hR i
    have ⟨N1, y1, h1⟩ := it_roundW Q I P n W (dl z) (dl_len z hz) R hR'
    have hl : (hF Q I n z).length <= W + 1 :=
      Nat.le_succ_of_le (Nat.le_trans (Found.Owf186.olen I (pe Q n) _) hmW)
    have ⟨N2, y2, h2⟩ := it_loopW Q I P n W hmW K (hF Q I n z) y1 h1.2.2 hl
      (fun j hj => hf (j + 1) (Nat.succ_lt_succ hj))
    refine Exists.intro (N1 + N2) (Exists.intro y2 (And.intro ?_ (And.intro (runs_seq _ _ _ _ _ _ R y1 y2 h1.2.1 h2.2.1) h2.2.2)))
    refine Nat.le_trans (Nat.add_le_add h1.1 h2.1) (Nat.le_of_eq ?_)
    generalize itB n (pe Q n) W (maxR I + 17) = B
    lib_nat

theorem iterW_len (Q : PE) (I : List Ins) (n W : Nat) (hmW : pe Q n <= W) :
    forall (K : Nat) (z : List Bool), z.length <= W + 1 -> (iterL (hF Q I n) K z).length <= W + 1
  | 0, _, hz => hz
  | K + 1, z, _ => iterW_len Q I n W hmW K (hF Q I n z)
      (Nat.le_succ_of_le (Nat.le_trans (Found.Owf186.olen I (pe Q n) _) hmW))

/-- The cost of the whole stage. -/
def itTW (n K X W E B : Nat) : Nat :=
  (4 * n + 2) + 2 + (3 * X + 1) + E + K * B + 1 + (3 * W + 1)

/-- The whole stage: the state after the first iterate whose flag is 0, without its flag. -/
theorem it_resW (Q : PE) (I : List Ins) (n K W : Nat) (z : List Bool) (hz : z.length <= W + 1) (hmW : pe Q n <= W)
    (hf : forall j, j < K -> lb (iterL (hF Q I n) j z) = true) (hK : lb (iterL (hF Q I n) K z) = false) (t : Nat)
    (ht : itTW n K z.length W (Found.Pnp36.ecost Q n) (itB n (pe Q n) W (maxR I + 17)) <= t) :
    resRM (IterW Q I) t (enc (tr n) (enc (tr 0) z)) = some (dl (iterL (hF Q I n) K z)) := by
  have P := partsW Q I
  let prog := IterW Q I
  let m := pe Q n
  let X0 := inpR (enc (tr n) (enc (tr 0) z))
  have u0 := unR prog 0 2 P.p0 rfl (tr n) (enc (tr 0) z) X0 (inpR_13 _)
  let U1 := Found.Pnp71.unOut 13 2 X0 (tr n) (enc (tr 0) z)
  have u1 := unR prog 7 4 P.p7 rfl (tr 0) z U1 (uo_S 13 2 rfl X0 _ _)
  let U2 := Found.Pnp71.unOut 13 4 U1 (tr 0) z
  have z2 : forall i, Nat.beq i 2 = false -> Nat.beq i 4 = false -> Nat.beq i 13 = false -> U2 i = [] :=
    fun i a b c => (uo_o 13 4 i b c U1 _ _).trans ((uo_o 13 2 i a c X0 _ _).trans (inp_other _ i c))
  have ⟨M1, hM1⟩ := mvR prog 14 13 1 P.p14 rfl z U2 (uo_S 13 4 rfl U1 _ _) (z2 1 rfl rfl rfl)
  have m2 : M1 2 = tr n := (hM1.2.2.2 2 rfl rfl).trans ((uo_o 13 4 2 rfl rfl U1 _ _).trans ((uo_X 13 2 X0 _ _).trans
    ((congrArg (revApp (tr n)) (inp_other _ 2 rfl)).trans (revApp_tr n))))
  have m4 : M1 4 = tr 0 := (hM1.2.2.2 4 rfl rfl).trans ((uo_X 13 4 U1 _ _).trans
    ((congrArg (revApp (tr 0)) ((uo_o 13 2 4 rfl rfl X0 _ _).trans (inp_other _ 4 rfl))).trans (revApp_tr 0)))
  have zM : forall i, Nat.beq i 1 = false -> Nat.beq i 2 = false -> Nat.beq i 4 = false -> M1 i = [] := by
    intro i a b c
    cases e : Nat.beq i 13 with
    | true => rw [Found.Pnp2.beq_eq i 13 e]; exact hM1.2.2.1
    | false => exact (hM1.2.2.2 i e a).trans (z2 i b c e)
  have hpre : Found.Pnp36.Pre 6 2 n 20 M1 :=
    And.intro (zM 6 rfl rfl rfl) (And.intro m2 (fun i hi => zM i (beq_gt i 1 (Nat.lt_of_lt_of_le (Nat.le_add_left 2 18) hi))
      (beq_gt i 2 (Nat.lt_of_lt_of_le (Nat.le_add_left 3 17) hi)) (beq_gt i 4 (Nat.lt_of_lt_of_le (Nat.le_add_left 5 15) hi))))
  have c3 := Found.Pnp36.comp_run 6 2 prog n rfl Q 3 20 19 M1 P.p19 hpre
    (Nat.le_add_right 4 16) (Nat.le_add_right 7 13) (Nat.le_add_right 3 17) rfl rfl
  rw [zM 3 rfl rfl rfl, app_nil'] at c3
  let S0 := upd M1 3 (tr m)
  have hS0 : forall i, S0 i = ist z n m 0 i := by
    refine ist_of S0 z n m 0 ?_ ?_ (upd_same M1 3 _) ?_ ?_
    · exact (upd_other M1 3 1 _ rfl).trans hM1.2.1
    · exact (upd_other M1 3 2 _ rfl).trans m2
    · exact (upd_other M1 3 4 _ rfl).trans m4
    · intro i a b c d
      exact (upd_other M1 3 i _ c).trans (zM i a b d)
  have ⟨N, Y, hY⟩ := it_loopW Q I P n W hmW K z S0 hS0 hz hf
  let zf := iterL (hF Q I n) K z
  have y1 : Y 1 = revApp zf [] := hY.2.2 1
  -- the flag is 0 or the state is empty: leave to the exit with dl zf on register 1
  have ex : Exists fun Y' => Runs prog 1 (hH Q) Y (oA Q I + 6) Y' /\ Y' 1 = revApp (dl zf) [] /\ Y' 16 = [] := by
    cases snoc_dl0 zf hK with
    | inl e =>
      have y1' : Y 1 = [] := by rw [y1, e]; rfl
      refine Exists.intro Y (And.intro (run1_pop_nil prog (hH Q) 1 (oA Q I + 6) (oA Q I + 6) (hH Q + 1) P.pH Y y1') ?_)
      refine And.intro ?_ (hY.2.2 16)
      rw [y1', e]
      rfl
    | inr e =>
      have y1' : Y 1 = false :: revApp (dl zf) [] := by rw [y1, e, revApp_snoc, dl_snoc]
      refine Exists.intro (upd Y 1 (revApp (dl zf) []))
        (And.intro (run1_pop_cons prog (hH Q) 1 (oA Q I + 6) (oA Q I + 6) (hH Q + 1) P.pH Y false _ y1') ?_)
      exact And.intro (upd_same Y 1 _) ((upd_other Y 1 16 _ rfl).trans (hY.2.2 16))
  have ⟨Y', e5, e5a, e5b⟩ := ex
  have ⟨Z, hZ⟩ := mvR prog (oA Q I + 6) 1 16 P.pX rfl (revApp (dl zf) []) Y' e5a e5b
  have all := runs_seq prog _ _ _ _ _ X0 Y' Z (runs_seq prog _ _ _ _ _ X0 Y Y' (runs_seq prog _ _ _ _ _ X0 S0 Y
    (runs_seq prog _ _ _ _ _ X0 M1 S0 (runs_seq prog _ _ _ _ _ X0 U2 M1 (runs_seq prog _ _ _ _ _ X0 U1 U2 u0 u1)
      hM1.1) c3) hY.2.1) e5) hZ.1
  rw [← P.len] at all
  rw [res_of_runs prog _ t _ _ all ?_, hZ.2.1, rev_rev]
  refine Nat.le_trans ?_ ht
  rw [tr_len, tr_len, len_revApp_nil]
  have hxf : (dl zf).length <= W := dl_len zf (iterW_len Q I n W hmW K z hz)
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_left hY.1 _) 1)
    (Nat.add_le_add_right (Nat.mul_le_mul_left 3 hxf) 1)

end Found.Pnp613

#print axioms Found.Pnp613.revApp_snoc
#print axioms Found.Pnp613.partsW
#print axioms Found.Pnp613.it_roundW
#print axioms Found.Pnp613.dl_snoc
#print axioms Found.Pnp613.lb_snoc
#print axioms Found.Pnp613.snoc_dl
#print axioms Found.Pnp613.snoc_dl0
#print axioms Found.Pnp613.dl_len'
#print axioms Found.Pnp613.dl_len
#print axioms Found.Pnp613.it_loopW
#print axioms Found.Pnp613.iterW_len
#print axioms Found.Pnp613.it_resW
