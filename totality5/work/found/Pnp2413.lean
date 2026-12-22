/-
  T330 piece 2413. found/Pnp2413 -- calling the universal verifier inside the end-case scan (cell 3, step (S0')).

  cu_run: if relocP 100 (uP k) sits at o in a program, the register file has 113 = enc z0 W and every other
  register from 100 on empty, then running it calls U on enc z0 W in the registers 100 + i (Pnp69.call_run with
  Pnp2402.u_run and Pnp2404.u_inside): within fB k |z0| + (bB z0 W on the branch |W| <= |z0|^(k+1)) more steps it
  ends at o + |uP k| with outBit 116 = uR k z0 W, the registers below 100 unchanged, the registers from 180 on
  still empty (U names only registers below 80, Pnp2407), and every register 100 + j no longer than
  |enc z0 W| + (the step bound) (Pnp2406.run_len).
    * le_split, uBd, cu_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2412
import lib.Semi

namespace Found.Pnp2413

set_option autoImplicit false

open Found.Pnp20 (Ins Cfg run)
open Found.Pnp21 (shift Frag Runs runs_seq)
open Found.Pnp4 (enc)
open Found.Pnp59 (inpR inpR_13 inpR_other)
open Found.Pnp67 (relocP Rel)
open Found.Pnp2400 (uP uR)
open Found.Pnp2401 (bB)
open Found.Pnp2402 (fB)

theorem le_split : forall (a b : Nat), a <= b -> Exists fun c => b = c + a
  | 0, b, _ => ⟨b, rfl⟩
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | a + 1, b + 1, h => by
    obtain ⟨c, hc⟩ := le_split a b (Nat.le_of_succ_le_succ h)
    exact ⟨c, by rw [hc]; rfl⟩

def uBd (k : Nat) (z0 W : List Bool) : Nat :=
  fB k z0.length + (match Nat.ble W.length (1 * z0.length ^ (k + 1)) with
    | true => bB z0 W
    | false => 0)

theorem cu_run (prog : List Ins) (o k : Nat) (hf : Frag prog o (relocP 100 (uP k))) (z0 W : List Bool)
    (N o0 : Nat) (x0 y : Nat -> List Bool) (h : Runs prog N o0 x0 o y) (y113 : y 113 = enc z0 W)
    (hy : forall i, 100 <= i -> Nat.beq i 113 = false -> y i = []) :
    Exists fun M => Exists fun q => M <= N + uBd k z0 W /\ Runs prog M o0 x0 (o + (uP k).length) q /\
      Found.Owf4.outBit (q 116) = uR k z0 W /\ (forall i, i < 100 -> q i = y i) /\
      (forall j, 80 <= j -> q (j + 100) = []) /\
      (forall j, (q (j + 100)).length <= (enc z0 W).length + uBd k z0 W) := by
  obtain ⟨NU, xf, rU, oU, bU⟩ := Found.Pnp2402.u_run k z0 W
  obtain ⟨N', hN', rU', hin⟩ := Found.Pnp2404.u_inside k NU _ xf rU
  have hR : Rel 100 (inpR (enc z0 W)) y y := by
    refine And.intro (fun i => ?_) (fun _ _ => rfl)
    cases hb : Nat.beq i 13 with
    | true =>
      rw [Found.Pnp2406.beq_true i 13 hb]
      exact y113.trans (inpR_13 _).symm
    | false =>
      rw [inpR_other _ i hb]
      apply hy (i + 100) (Nat.le_add_left 100 i)
      show Nat.beq (i + 100) (13 + 100) = false
      rw [Found.Pnp56.beq_add_r]
      exact hb
  obtain ⟨q, rq, q1, q2⟩ := Found.Pnp69.call_run prog o 100 (uP k) hf N' _ xf y y hR rU' hin
  have hb : N' <= uBd k z0 W := Nat.le_trans hN' bU
  have xfE : forall j, xf j = (run (uP k) N' (Cfg.mk 0 (inpR (enc z0 W)))).regs j := fun j => (rU'.2 j).symm
  refine Exists.intro (N + N') (Exists.intro q (And.intro (Nat.add_le_add_left hb N)
    (And.intro (runs_seq _ _ _ _ _ _ _ _ _ h rq) (And.intro ?_ (And.intro q2 (And.intro ?_ ?_))))))
  · show Found.Owf4.outBit (q (16 + 100)) = uR k z0 W
    rw [q1 16]
    exact oU
  · intro j hj
    rw [q1 j, xfE j, Found.Pnp2406.run_frame 80 (uP k) (Found.Pnp2407.u_regs k) j hj N' _]
    apply inpR_other _ j
    have l13 : 13 < 80 := Found.Pnp2367.ble_le 14 80 rfl
    exact Found.Pnp2406.beq_gt j 13 (Nat.lt_of_lt_of_le l13 hj)
  · intro j
    rw [q1 j, xfE j]
    have a := Found.Pnp2406.run_len (uP k) j N' (Cfg.mk 0 (inpR (enc z0 W)))
    have b : ((inpR (enc z0 W)) j).length <= (enc z0 W).length := by
      cases hb : Nat.beq j 13 with
      | true =>
        rw [Found.Pnp2406.beq_true j 13 hb, inpR_13]
        exact Nat.le_refl _
      | false =>
        rw [inpR_other _ j hb]
        exact Nat.zero_le _
    exact Nat.le_trans a (Nat.add_le_add b hb)

end Found.Pnp2413

#print axioms Found.Pnp2413.le_split
#print axioms Found.Pnp2413.cu_run
