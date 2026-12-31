/-
  T330 piece 3641. found/Pnp3641 -- S5 without the gate normalization hypothesis.
  Pnp3634 transferred a gate-count lower bound to the wire-count lower bound used by w5_not_inAccD (Pnp3519) under the
  hypothesis GateNorm e. Window 4's powlb_gates_acc (lib/acc/AccPowGates, by the circuit normalization gate_norm_acc of
  lib/acc/AccGateCnt: a CompG circuit becomes a CompGt circuit with W + D + 25 gates) needs no such hypothesis, so a
  gate-count lower bound PowLB (CompGt (AccG (M!))) for every M already rules W5-STCONN out of InAccD.
    * w5_not_inAccD_gatesN.
  Lean 4 core only, proofs by hand, no axioms.
-/
import found.Pnp3519
import lib.acc.AccPowGates

namespace Found.Pnp3641
set_option autoImplicit false

/-- **S5 from a gate-count lower bound, with no normalization hypothesis.** -/
theorem w5_not_inAccD_gatesN (c1' : Nat)
    (hL : forall M, LibAccAmpW5.PowLB (LibAccCompGt.CompGt (LibAccW5SplitG.AccG (LibAccFmSize.fac M))) 1 0 c1') :
    Not (Found.Pnp2329.InAccD Found.Pnp3493.W5L) :=
  Found.Pnp3519.w5_not_inAccD (fun M => LibAccPowGates.powlb_gates_acc M c1' (hL M))

end Found.Pnp3641

#print axioms Found.Pnp3641.w5_not_inAccD_gatesN
