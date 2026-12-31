/-
  T330 piece 3634. found/Pnp3634 -- S5: transfer of the power lower bound from gate count to wire count.
  A wire-counted circuit class Comp whose circuits are, up to an additive constant e, circuits of a monotone
  gate-counted class Comp' inherits the power lower bound PowLB from Comp' (powlb_transfer). For W5-STCONN
  with ACC gates (window 4's LibAccCompGt.CompGt): a gate lower bound PowLB (CompGt (AccG M)) gives the wire
  lower bound PowLB (CompG (AccG M)) that Pnp3519.w5_not_inAccD needs, provided every layered circuit has at
  most e more gates than wires (GateNorm M e). GateNorm is a hypothesis of the theorems here, never an axiom.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Semi
import lib.acc.AccCompGt
import found.Pnp3519

namespace Found.Pnp3634
set_option autoImplicit false

/-- the size factor of PowLB is at least the additive constant it has to absorb. -/
theorem absorb (P A B X e c : Nat) (hP : 1 ≤ P) (hA : 1 ≤ A) (hB : 1 ≤ B) :
    P * (X * A * B) + e ≤ P * ((X + e + c) * A * B) := by
  have h0 : e * 1 ≤ e * (P * (A * B)) := Nat.mul_le_mul_left e (Nat.mul_le_mul hP (Nat.mul_le_mul hA hB))
  have h2 : e * (P * (A * B)) = P * (e * A * B) := by lib_nat
  have h1 : e ≤ P * (e * A * B) := by
    rw [← h2]
    exact Nat.le_trans (Nat.le_of_eq (Nat.mul_one e).symm) h0
  have s : P * ((X + e + c) * A * B) = P * (X * A * B) + P * (e * A * B) + P * (c * A * B) := by lib_nat
  rw [s]
  exact Nat.le_trans (Nat.add_le_add_left h1 _) (Nat.le_add_right _ _)

/-- **powlb_transfer**: if every Comp circuit of size W is a Comp' circuit of size W + e and Comp' is monotone,
    then the power lower bound for Comp' (any c1') gives the power lower bound for Comp. -/
theorem powlb_transfer (Comp Comp' : Nat → Nat → Nat → Prop) (hM : LibAccAmpW5.Mono Comp') (e : Nat)
    (hT : ∀ n D W, Comp n D W → Comp' n D (W + e)) (a c0 c1 c1' : Nat)
    (hL : LibAccAmpW5.PowLB Comp' a c0 c1') : LibAccAmpW5.PowLB Comp a c0 c1 := fun C k d0 =>
  match hL (C + c1 + e) k d0 with
  | ⟨t, m, hm, hn⟩ => ⟨t, m, hm, fun hC =>
      hn (hM _ _ _ _ _ (hT _ _ _ hC) (Nat.le_refl _)
        (absorb ((a + 1) ^ t * (t + 1)) (m ^ k) (m ^ t) (C + c1) e c1'
          (Nat.mul_le_mul (LibAccAmpW5.one_le_pw (a + 1) (Nat.le_add_left 1 a) t) (Nat.le_add_left 1 t))
          (LibAccAmpW5.one_le_pw m hm k) (LibAccAmpW5.one_le_pw m hm t)))⟩

/-- the gate normalization statement: every layered circuit has at most e more gates than wires. -/
def GateNorm (e : Nat) : Prop := ∀ L : List (LibAccDepGen.Lay × Nat), LibAccCompGt.gC L ≤ LibAccW5Split.wC L + e

/-- **powlb_of_gates**: under GateNorm e, the gate lower bound for W5-STCONN with ACC gates gives the wire
    lower bound. -/
theorem powlb_of_gates (G : (Nat → Nat) → Prop) (e : Nat) (hN : GateNorm e) (a c0 c1 c1' : Nat)
    (hL : LibAccAmpW5.PowLB (LibAccCompGt.CompGt G) a c0 c1') :
    LibAccAmpW5.PowLB (LibAccW5SplitG.CompG G) a c0 c1 :=
  powlb_transfer _ _ (LibAccCompGt.w5_monoGt G) e
    (fun n D W h => LibAccCompGt.compGt_of_compG G (fun W => W + e) (fun _ _ h => Nat.add_le_add_right h e)
      hN n D W h) a c0 c1 c1' hL

/-- **w5_not_inAccD_gates**: S5 from gate lower bounds: under GateNorm e and the gate power lower bound for
    every modulus bound M, W5-STCONN is not in InAccD. -/
theorem w5_not_inAccD_gates (e : Nat) (hN : GateNorm e) (c1' : Nat)
    (hL : ∀ M, LibAccAmpW5.PowLB (LibAccCompGt.CompGt (LibAccW5SplitG.AccG (LibAccFmSize.fac M))) 1 0 c1') :
    Not (Found.Pnp2329.InAccD Found.Pnp3493.W5L) :=
  Found.Pnp3519.w5_not_inAccD (fun M => powlb_of_gates _ e hN 1 0 0 c1' (hL M))

end Found.Pnp3634

#print axioms Found.Pnp3634.absorb
#print axioms Found.Pnp3634.powlb_transfer
#print axioms Found.Pnp3634.powlb_of_gates
#print axioms Found.Pnp3634.w5_not_inAccD_gates
