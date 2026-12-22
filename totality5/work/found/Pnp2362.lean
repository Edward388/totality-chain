/-
  T330 piece 2362. found/Pnp2362 -- setting up a register pass of the replay verifier (cell 3, step (S0')).

  The verifier keeps the input x of the replayed program in register 35 and the code of the witness record in
  register 36. setupP (62 instructions): DUP 36 -> 30 (Pnp2360) lays a fresh copy of the record code, is13P (Pnp2361)
  tests the register index, and when it is 13 DUP 35 -> 31 lays the input as the starting stack. setup_run: from the
  invariant with an empty record and stack, the run ends with the invariant at the record code and the starting stack
  inpR x r (Pnp59) of register r, every register outside 20--34 kept, within 10|code| + 10|x| + 8r + 30 steps.
    * inv_ws, dup_keep, setupP, bnd_s, bnd_s0, setup_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2361
import lib.Semi

namespace Found.Pnp2362

set_option autoImplicit false

open Found.Pnp20 (Ins upd revApp selR)
open Found.Pnp21 (shift Frag Runs runs_seq)
open Found.Pnp59 (inpR)
open Found.Pnp2338 (rcode)
open Found.Pnp2342 (frag_mid)
open Found.Pnp2346 (memN)
open Found.Pnp2347 (frag_pre runs_N)
open Found.Pnp2353 (Inv Keep regs out_of)
open Found.Pnp2360 (dupP dup_run app_nil2)
open Found.Pnp2361 (is13P is13_run)

theorem inv_ws (p : List Ins) (pc r : Nat) (w s w' s' : List Bool) (x y : Nat -> List Bool) (hI : Inv p pc w s r x)
    (h30 : y 30 = w') (h31 : y 31 = s') (hk : forall i, Nat.beq i 30 = false -> Nat.beq i 31 = false -> y i = x i) :
    Inv p pc w' s' r y :=
  Found.Pnp2353.Inv.mk ((hk 20 rfl rfl).trans hI.h20) ((hk 21 rfl rfl).trans hI.h21) ((hk 22 rfl rfl).trans hI.h22)
    ((hk 23 rfl rfl).trans hI.h23) ((hk 24 rfl rfl).trans hI.h24) ((hk 25 rfl rfl).trans hI.h25)
    ((hk 26 rfl rfl).trans hI.h26) ((hk 27 rfl rfl).trans hI.h27) ((hk 28 rfl rfl).trans hI.h28)
    ((hk 29 rfl rfl).trans hI.h29) h30 h31 ((hk 32 rfl rfl).trans hI.h32) ((hk 33 rfl rfl).trans hI.h33)
    ((hk 34 rfl rfl).trans hI.h34)

theorem dup_keep (A B T1 T2 : Nat) (x y : Nat -> List Bool) (hA : y A = x A) (h1 : y T1 = []) (h2 : y T2 = [])
    (x1 : x T1 = []) (x2 : x T2 = []) (hk : forall i, memN i [A, B, T1, T2] = false -> y i = x i) :
    forall i, Nat.beq i B = false -> y i = x i := by
  intro i hB
  cases cA : Nat.beq i A with
  | true => rw [Nat.eq_of_beq_eq_true cA]; exact hA
  | false =>
    cases c1 : Nat.beq i T1 with
    | true => rw [Nat.eq_of_beq_eq_true c1, h1, x1]
    | false =>
      cases c2 : Nat.beq i T2 with
      | true => rw [Nat.eq_of_beq_eq_true c2, h2, x2]
      | false =>
        apply hk i
        show (Nat.beq i A || (Nat.beq i B || (Nat.beq i T1 || (Nat.beq i T2 || false)))) = false
        rw [cA, hB, c1, c2]
        rfl

def setupP : List Ins := dupP 36 30 33 34 ++ ((is13P 28 45).map (shift 17) ++ ((dupP 35 31 33 34).map (shift 45) ++ []))

theorem bnd_s (C X r N1 : Nat) (h1 : N1 <= 8 * r + 20) :
    10 * C + 3 + N1 + (10 * X + 3) <= 10 * C + 10 * X + 8 * r + 30 := by
  have e : 10 * C + 10 * X + 8 * r + 30 = 10 * C + 3 + (8 * r + 20) + (10 * X + 3) + 4 := by lib_nat
  rw [e]
  exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left h1 _) _) (Nat.le_add_right _ _)

theorem bnd_s0 (C X r N1 : Nat) (h1 : N1 <= 8 * r + 20) :
    10 * C + 3 + N1 <= 10 * C + 10 * X + 8 * r + 30 := by
  have e : 10 * C + 10 * X + 8 * r + 30 = 10 * C + 3 + (8 * r + 20) + (10 * X + 7) := by lib_nat
  rw [e]
  exact Nat.le_trans (Nat.add_le_add_left h1 _) (Nat.le_add_right _ _)

set_option maxRecDepth 8000 in
theorem setup_run (prog : List Ins) (o : Nat) (hf : Frag prog o setupP) (p : List Ins) (r : Nat)
    (t : List (Option Bool)) (x : Nat -> List Bool) (hI : Inv p 0 [] [] r x) (h36 : x 36 = rcode t) :
    Exists fun N => Exists fun y => N <= 10 * (rcode t).length + 10 * (x 35).length + 8 * r + 30 /\
      Runs prog N o x (o + 62) y /\ Inv p 0 (rcode t) (inpR (x 35) r) r y /\ Keep x y := by
  have hf0 : Frag prog o (dupP 36 30 33 34) := frag_pre prog o _ _ hf
  have hf1 : Frag prog (o + 17) (is13P 28 45) := frag_mid prog o (dupP 36 30 33 34) (is13P 28 45) _ hf
  have hf2 : Frag prog (o + 45) (dupP 35 31 33 34) :=
    frag_mid prog o (dupP 36 30 33 34 ++ (is13P 28 45).map (shift 17)) (dupP 35 31 33 34) [] hf
  cases dup_run prog o 36 30 33 34 hf0 rfl rfl rfl rfl rfl rfl x hI.h33 hI.h34 with
  | intro y1 hy1 =>
  have k1 := dup_keep 36 30 33 34 x y1 hy1.2.1 hy1.2.2.2.1 hy1.2.2.2.2.1 hI.h33 hI.h34 hy1.2.2.2.2.2
  have I1 : Inv p 0 (rcode t) [] r y1 := inv_ws p 0 r [] [] (rcode t) [] x y1 hI
    (by rw [hy1.2.2.1, h36, hI.h30, app_nil2]) ((k1 31 rfl).trans hI.h31) (fun i a _ => k1 i a)
  have K1 : Keep x y1 := fun i h => k1 i (out_of i h).a30
  cases is13_run prog (o + 17) 28 45 hf1 r y1 I1.h32 I1.h33 I1.h34 with
  | intro N1 hN1 =>
  cases hb : Nat.beq r 13 with
  | false =>
    have q := hN1.2
    rw [hb] at q
    have s2 := runs_seq _ _ _ _ _ _ _ _ _ hy1.1 q
    rw [h36] at s2
    have e : inpR (x 35) r = [] := by
      show selR (Nat.beq r 13) (x 35) [] = []
      rw [hb]
      rfl
    rw [e]
    exact Exists.intro _ (Exists.intro y1 (And.intro (bnd_s0 _ _ r N1 hN1.1) (And.intro s2 (And.intro I1 K1))))
  | true =>
    have q := hN1.2
    rw [hb] at q
    have s2 := runs_seq _ _ _ _ _ _ _ _ _ hy1.1 q
    rw [h36] at s2
    cases dup_run prog (o + 45) 35 31 33 34 hf2 rfl rfl rfl rfl rfl rfl y1 I1.h33 I1.h34 with
    | intro y2 hy2 =>
    have s3 := runs_seq _ _ _ _ _ _ _ _ _ s2 hy2.1
    have k2 := dup_keep 35 31 33 34 y1 y2 hy2.2.1 hy2.2.2.2.1 hy2.2.2.2.2.1 I1.h33 I1.h34 hy2.2.2.2.2.2
    have y35 : y1 35 = x 35 := K1 35 rfl
    have e : inpR (x 35) r = x 35 := by
      show selR (Nat.beq r 13) (x 35) [] = x 35
      rw [hb]
      rfl
    rw [e]
    have I2 : Inv p 0 (rcode t) (x 35) r y2 := inv_ws p 0 r (rcode t) [] (rcode t) (x 35) y1 y2 I1
      ((k2 30 rfl).trans I1.h30) (by rw [hy2.2.2.1, y35, I1.h31, app_nil2]) (fun i _ b => k2 i b)
    have K2 : Keep x y2 := fun i h => (k2 i (out_of i h).a31).trans (K1 i h)
    refine Exists.intro _ (Exists.intro y2 (And.intro ?_ (And.intro s3 (And.intro I2 K2))))
    rw [y35]
    exact bnd_s _ _ r N1 hN1.1

end Found.Pnp2362
#print axioms Found.Pnp2362.inv_ws
#print axioms Found.Pnp2362.dup_keep
#print axioms Found.Pnp2362.setupP
#print axioms Found.Pnp2362.bnd_s
#print axioms Found.Pnp2362.bnd_s0
#print axioms Found.Pnp2362.setup_run
