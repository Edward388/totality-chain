/-
  lang/Iso11U11z — T51 / G4 (b2), step (E1b-T11 + E1a): **the ramified prime: a(11n) = a(n)** for
  a(k) = [q^k] η(z)²η(11z)² (Iso11T2z.a), i.e. a₁₁ = 1. Both rows of B(11) are the identity: the elements with
  11 | N x (resp. 11 | qA x) form one sublattice isometric to Λ (resp. A) after scaling by 1/11
  (Iso11T11w.u11_row1, Iso11R11w.u11_row2), so r₁(11n) = r₁(n) and r_A(11n) = r_A(n); then r₁ − r_A = 4a
  (Iso11E1e.e1a_eta).
  Lean 4 core only, proofs by hand (lib_int, lib_nat), no axioms.
-/
import lang.Iso11T2z
import lang.Iso11T11w
import lang.Iso11R11w

namespace Iso11U11z

open BijCount (P4 ZZ inB box4)
open YMChain (sumK)
open Iso11E1a (R1 RA one)
open Iso11T2z (a S1 SA e1a R1_ext RA_ext le_mul cle four_cancel)

set_option maxHeartbeats 0 in
/-- r₁(11n) = r₁(n). -/
theorem s1_11 (n : Nat) : S1 (11 * n) = S1 n := by
  have r := Iso11T11w.u11_row1 n one
  have e0 : sumK ZZ (Iso11T11w.Pall n one) (box4 (132 * n)) = S1 (11 * n) :=
    R1_ext (11 * n) (132 * n) (192 * (11 * n)) (Nat.le_of_eq (by lib_nat)) (le_mul 12 192 (11 * n) (cle _ _ rfl))
  have e1 : sumK ZZ (Iso11T11c.Q1 n one) (box4 (120 * n)) = S1 n :=
    R1_ext n (120 * n) (192 * n) (le_mul 12 120 n (cle _ _ rfl)) (le_mul 12 192 n (cle _ _ rfl))
  rw [e0, e1] at r
  exact r

set_option maxHeartbeats 0 in
/-- r_A(11n) = r_A(n). -/
theorem sA_11 (n : Nat) : SA (11 * n) = SA n := by
  have r := Iso11R11w.u11_row2 n one
  have e0 : sumK ZZ (Iso11R11w.Pall n one) (box4 (1320 * n)) = SA (11 * n) :=
    RA_ext (11 * n) (1320 * n) (192 * (11 * n)) (Nat.le_of_eq (by lib_nat)) (le_mul 120 192 (11 * n) (cle _ _ rfl))
  have e1 : sumK ZZ (Iso11R11c.Q1 n one) (box4 (120 * n)) = SA n :=
    RA_ext n (120 * n) (192 * n) (Nat.le_refl _) (le_mul 120 192 n (cle _ _ rfl))
  rw [e0, e1] at r
  exact r

/-- **T₁₁: a(11n) = a(n).** -/
theorem t11 (n : Nat) : a (11 * n) = a n := by
  have f := e1a (11 * n)
  have g := e1a n
  rw [s1_11 n, sA_11 n] at f
  apply four_cancel
  generalize a (11 * n) = x at f ⊢
  generalize a n = z at g ⊢
  generalize S1 n = s at f g
  generalize SA n = t at f g
  calc 4 * x = (t + 4 * x) - t := by lib_int
    _ = s - t := by rw [← f]
    _ = (t + 4 * z) - t := by rw [g]
    _ = 4 * z := by lib_int

end Iso11U11z

#print axioms Iso11U11z.s1_11
#print axioms Iso11U11z.sA_11
#print axioms Iso11U11z.t11
