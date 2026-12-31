/-
  T330 generated piece Sn3480 (gen_seedless.py from found/Nc3480, seedless count of Pnp3613/Pnp3614). found/Sn3480 -- H67 route (i), near-linear decider, step (c4g-14c-8f-3): the output block.
  After the round loop the state register 1 holds the round-N state v and the work registers 2, 3, 4, 5 and the scratch
  registers from 11 on are empty (the phase condition QL, Pnp3424). The output block is one call (call_at, Pnp3403) that
  replaces register 1 by hO (false :: v) for a register program hO (CompRMD), followed by mvallP 1 16 (Pnp2343), which
  moves it into the output register 16 (= 5 + 11, empty since it is a scratch register). The block ends with
  register 16 = revApp (hO (false :: v)) [] in at most the call bound plus 3 |hO (false :: v)| + 1 steps; the registers
  below 11 other than 1, ..., 5 keep their values (out_run). out_QL reads the hypotheses off QL at round N.
    * out_run, out_QL (lt11 from Pnp3476).
  CIC dependence: none.
-/
import found.Pnp3403
import found.Sn3424
import found.Pnp2343
import found.Sn3476
import found.Sl3585
import found.Pnp3614
namespace Found.Sn3480
set_option autoImplicit false
open Found.Sl3585 (eB callAt call_at)
open Found.Pnp3 (PE pe)
open Found.Pnp20 (Ins revApp)
open Found.Pnp21 (Frag Runs runs_seq)
open Found.Owf127 (maxR)
open Found.Owf129 (Sub)
open Found.Owf170 (callB)
open Found.Pnp3352 (CompRMD)

open Found.Sn3424 (QL)
open Found.Sn3415 (itG)
open Found.Pnp2343 (mvallP mvall_run)
open Found.Sn3476 (lt11)

/-- **the output block.** -/
theorem out_run (PO : List Bool -> Prop) (FO : List Ins) (eO : PE) (hO : List Bool -> List Bool) (cO : CompRMD PO FO eO hO)
    (prog : List Ins) (z m : Nat) (hs : Sub prog z (callAt z 11 1 2 3 4 5 m FO))
    (hf : Frag prog (eB z m 11 FO + 11) (mvallP 1 16))
    (v : List Bool) (hy : PO (false :: v)) (hm : pe eO (false :: v).length <= m)
    (x : Nat -> List Bool) (x1 : x 1 = v) (x2 : x 2 = []) (x3 : x 3 = []) (x4 : x 4 = []) (x5 : x 5 = [])
    (xs : forall d, x (d + 11) = []) :
    Exists fun N => Exists fun y : Nat -> List Bool =>
      N <= ((3 * v.length + 1) + (3 * v.length + 1) + 1 + m) + callB (false :: v).length m (maxR FO + 17) +
        ((3 * (hO (false :: v)).length + 1) + (3 * (hO (false :: v)).length + 1)) + 1 + (3 * (hO (false :: v)).length + 1) /\
      Runs prog N z x (eB z m 11 FO + 11 + 5) y /\ y 16 = revApp (hO (false :: v)) [] /\ y 1 = [] /\
      (forall i, i < 11 -> Nat.beq i 1 = false -> Nat.beq i 2 = false -> Nat.beq i 3 = false -> Nat.beq i 4 = false ->
        Nat.beq i 5 = false -> Nat.beq i 16 = false -> y i = x i) :=
  match call_at PO FO eO hO cO prog z 11 1 2 3 4 5 m hs (lt11 1 9 rfl) (lt11 2 8 rfl) (lt11 3 7 rfl) (lt11 4 6 rfl)
    (lt11 5 5 rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl v hy hm x x1 x2 x3 x4 x5 xs with
  | ⟨N1, R2, hN1, hR1, a1, _, _, _, _, as, ao⟩ =>
    match mvall_run prog (eB z m 11 FO + 11) 1 16 hf rfl (hO (false :: v)) [] R2 a1 (as 5) with
    | ⟨y, hR2, y1, y16, yo⟩ =>
      ⟨N1 + (3 * (hO (false :: v)).length + 1), y, Nat.add_le_add_right hN1 _, runs_seq prog _ _ _ _ _ _ _ _ hR1 hR2,
        y16, y1, fun i hi h1 h2 h3 h4 h5 h16 => (yo i h1 h16).trans (ao i hi h1 h2 h3 h4 h5)⟩

/-- the hypotheses of the output block from the phase condition at round N. -/
theorem out_QL (h h2 : List Bool -> List Bool) (src v0 : List Bool) (x0 x : Nat -> List Bool) (N : Nat)
    (hq : QL 11 1 2 3 4 5 6 7 8 9 10 h h2 src v0 x0 N x) :
    x 1 = itG h h2 src N v0 /\ x 2 = [] /\ x 3 = [] /\ x 4 = [] /\ x 5 = [] /\ (forall d, x (d + 11) = []) :=
  ⟨hq.1, hq.2.2.2.2.2.1, hq.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.2.1⟩

end Found.Sn3480

#print axioms Found.Sn3480.out_run
#print axioms Found.Sn3480.out_QL
