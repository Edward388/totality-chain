/-
  lib/acc/AccPowGates.lean — T46 shared library (P vs NP cell 5' round 1718). Window 5's powlb_transfer (found/Pnp3634)
  takes a constant overhead e; the normalization LibAccGateCnt.gate_norm_acc gives the overhead D + 25, depending on
  the depth. Since the depth in PowLB is (t+1)(d0+c0), it is absorbed by enlarging the constant C (absorbD,
  powlb_transferD). Hence the gate power lower bound for ACC gates of modulus fac M implies the wire power lower bound
  with no further hypothesis (powlb_gates_acc): this removes the GateNorm hypothesis of window 5's w5_not_inAccD_gates.
    one_le_mul_l, le_mul_r1, absorbD, powlb_transferD, fac_pos, powlb_gates_acc
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccGateCnt
import lib.acc.AccFmSize

namespace LibAccPowGates
set_option autoImplicit false
open LibAccAmpW5 (Mono PowLB one_le_pw)

theorem one_le_mul_l (x y : Nat) (hy : 1 ≤ y) : x ≤ y * x := by
  have h := Nat.mul_le_mul_right x hy
  rw [Nat.one_mul] at h
  exact h

theorem le_mul_r1 (x y : Nat) (hy : 1 ≤ y) : x ≤ x * y := by
  have h := Nat.mul_le_mul_left x hy
  rw [Nat.mul_one] at h
  exact h

/-- **the depth term is absorbed** by enlarging the constant. -/
theorem absorbD (Y T P1 P2 A e d c : Nat) (hY : 1 ≤ Y) (hT : 1 ≤ T) (h1 : 1 ≤ P1) (h2 : 1 ≤ P2) :
    Y * T * (A * P1 * P2) + T * d + e ≤ Y * T * ((A + e + d + c) * P1 * P2) := by
  have eR : Y * T * ((A + e + d + c) * P1 * P2) = Y * T * (A * P1 * P2) + Y * T * ((e + d + c) * P1 * P2) := by
    generalize Y * T = u
    lib_nat
  rw [eR, Nat.add_assoc]
  apply Nat.add_le_add_left
  have q1 : e + d + c ≤ (e + d + c) * P1 * P2 :=
    Nat.le_trans (le_mul_r1 _ P1 h1) (le_mul_r1 _ P2 h2)
  have q2 : T * (e + d + c) ≤ Y * T * ((e + d + c) * P1 * P2) := by
    have a := Nat.mul_le_mul_left T q1
    have b := one_le_mul_l (T * ((e + d + c) * P1 * P2)) Y hY
    refine Nat.le_trans a (Nat.le_trans b (Nat.le_of_eq ?_))
    generalize (e + d + c) * P1 * P2 = z
    lib_nat
  have q3 : T * d + e ≤ T * (e + d + c) := by
    have a : e ≤ T * e := one_le_mul_l e T hT
    have b : T * (e + d + c) = T * e + T * d + T * c := by lib_nat
    rw [b, Nat.add_comm (T * d) e, Nat.add_assoc]
    exact Nat.le_trans (Nat.add_le_add_right a _) (Nat.add_le_add_left (Nat.le_add_right _ _) _)
  exact Nat.le_trans q3 q2

/-- **transfer with a depth-dependent overhead.** -/
theorem powlb_transferD (Comp Comp' : Nat → Nat → Nat → Prop) (hM : Mono Comp') (e : Nat)
    (hT : ∀ n D W, Comp n D W → Comp' n D (W + D + e)) (a c0 c1 c1' : Nat)
    (hL : PowLB Comp' a c0 c1') : PowLB Comp a c0 c1 := fun C k d0 =>
  match hL (C + c1 + e + (d0 + c0)) k d0 with
  | ⟨t, m, hm, hn⟩ => ⟨t, m, hm, fun hC =>
      hn (hM _ _ _ _ _ (hT _ _ _ hC) (Nat.le_refl _)
        (absorbD ((a + 1) ^ t) (t + 1) (m ^ k) (m ^ t) (C + c1) e (d0 + c0) c1'
          (one_le_pw (a + 1) (Nat.le_add_left 1 a) t) (Nat.le_add_left 1 t)
          (one_le_pw m hm k) (one_le_pw m hm t)))⟩

theorem fac_pos : ∀ M, 0 < LibAccFmSize.fac M
  | 0 => Nat.one_pos
  | M + 1 => Nat.mul_le_mul (fac_pos M) (Nat.succ_pos M)

/-- **gate lower bounds suffice**: no GateNorm hypothesis. -/
theorem powlb_gates_acc (M c1' : Nat)
    (hL : PowLB (LibAccCompGt.CompGt (LibAccW5SplitG.AccG (LibAccFmSize.fac M))) 1 0 c1') :
    PowLB (LibAccW5SplitG.CompG (LibAccW5SplitG.AccG (LibAccFmSize.fac M))) 1 0 0 :=
  powlb_transferD _ _ (LibAccCompGt.w5_monoGt _) 25
    (fun n D W h => LibAccGateCnt.gate_norm_acc (LibAccFmSize.fac M) (fac_pos M) n D W h) 1 0 0 c1' hL

end LibAccPowGates

#print axioms LibAccPowGates.one_le_mul_l
#print axioms LibAccPowGates.le_mul_r1
#print axioms LibAccPowGates.absorbD
#print axioms LibAccPowGates.powlb_transferD
#print axioms LibAccPowGates.fac_pos
#print axioms LibAccPowGates.powlb_gates_acc
