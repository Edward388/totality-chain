/-
  lang/Iso11T3z — T51 / G4 (b2), step (E1b-T3 + E1a): **T₃ acts on η(z)²η(11z)² by −1**:
  with a(k) = [q^k] η(z)²η(11z)² (Iso11T2z.a),
    a(3n) = −a(n)                 (3 ∤ n)
    a(9m) + 3 a(m) = −a(3m)       (all m)
  i.e. a(3n) + 3 a(n/3) = a₃ a(n) with a₃ = −1. Proof: the two rows of B(3) (Iso11T3w.t3_row1, Iso11R3w.t3_row2) with
  weight 1, subtracted, and r₁ − r_A = 4a (Iso11E1e.e1a_eta), all counts moved into one box (Iso11T2z.box4_ext).
  Lean 4 core only, proofs by hand (lib_int, lib_nat), no axioms.
-/
import lang.Iso11T2z
import lang.Iso11T3w
import lang.Iso11R3w

namespace Iso11T3z

open BijCount (P4 ZZ inB box4)
open FiniteRecChain (ite_pos' ite_neg')
open YMChain (sumK sumK_ext)
open Iso11T2f (qn)
open Iso11T2h (qA4)
open Iso11E1a (R1 RA one)
open Iso11T2z (a S1 SA e1a R1_ext RA_ext le_mul cle four_cancel)

/-- row 1 of B(3), weight 1: S1(3n) + 3 Y1 = 2 S1(n) + 2 SA(n). -/
theorem row1 (n : Nat) :
    S1 (3 * n) + 3 * sumK ZZ (Iso11T3w.Qv n one) (box4 (36 * n)) = S1 n + S1 n + SA n + SA n := by
  have r := Iso11T3w.t3_row1 n one
  have e0 : sumK ZZ (Iso11T3w.Pall n one) (box4 (36 * n)) = S1 (3 * n) :=
    R1_ext (3 * n) (36 * n) (192 * (3 * n)) (Nat.le_of_eq (by lib_nat)) (le_mul 12 192 (3 * n) (cle _ _ rfl))
  have x1 : sumK ZZ (R1 n) (box4 (120 * n)) = S1 n :=
    R1_ext n (120 * n) (192 * n) (le_mul 12 120 n (cle _ _ rfl)) (le_mul 12 192 n (cle _ _ rfl))
  have xA : sumK ZZ (RA n) (box4 (120 * n)) = SA n :=
    RA_ext n (120 * n) (192 * n) (Nat.le_refl _) (le_mul 120 192 n (cle _ _ rfl))
  have e1 : sumK ZZ (Iso11T3c.Q1 n one) (box4 (120 * n)) = S1 n := x1
  have e2 : sumK ZZ (Iso11T3c.Q2 n one) (box4 (120 * n)) = S1 n := x1
  have e3 : sumK ZZ (Iso11T3c.Q3 n one) (box4 (120 * n)) = SA n := xA
  have e4 : sumK ZZ (Iso11T3c.Q4 n one) (box4 (120 * n)) = SA n := xA
  rw [e0, e1, e2, e3, e4] at r
  exact r

/-- row 2 of B(3), weight 1: SA(3n) + 3 YA = SA(n) + 3 S1(n). -/
theorem row2 (n : Nat) :
    SA (3 * n) + 3 * sumK ZZ (Iso11R3w.Qv n one) (box4 (360 * n)) = SA n + S1 n + S1 n + S1 n := by
  have r := Iso11R3w.t3_row2 n one
  have e0 : sumK ZZ (Iso11R3w.Pall n one) (box4 (360 * n)) = SA (3 * n) :=
    RA_ext (3 * n) (360 * n) (192 * (3 * n)) (Nat.le_of_eq (by lib_nat)) (le_mul 120 192 (3 * n) (cle _ _ rfl))
  have x1 : sumK ZZ (R1 n) (box4 (120 * n)) = S1 n :=
    R1_ext n (120 * n) (192 * n) (le_mul 12 120 n (cle _ _ rfl)) (le_mul 12 192 n (cle _ _ rfl))
  have xA : sumK ZZ (RA n) (box4 (120 * n)) = SA n :=
    RA_ext n (120 * n) (192 * n) (Nat.le_refl _) (le_mul 120 192 n (cle _ _ rfl))
  have e1 : sumK ZZ (Iso11R3c.Q1 n one) (box4 (120 * n)) = SA n := xA
  have e2 : sumK ZZ (Iso11R3c.Q2 n one) (box4 (120 * n)) = S1 n := x1
  have e3 : sumK ZZ (Iso11R3c.Q3 n one) (box4 (120 * n)) = S1 n := x1
  have e4 : sumK ZZ (Iso11R3c.Q4 n one) (box4 (120 * n)) = S1 n := x1
  rw [e0, e1, e2, e3, e4] at r
  exact r

/-- 3u = 3m + r with r ∈ {1, 2} is impossible. -/
theorem not3 (u : Int) (m r : Nat) (hr : r ≤ 2) (hr0 : r ≠ 0) (h : 3 * u = Int.ofNat (3 * m + r)) : False := by
  have a1 : ResP.rs 2 (3 * u) = 0 := Iso11T3a.rs_mul3 u
  have a2 : ResP.rs 2 (Int.ofNat (3 * m + r)) = r :=
    ResP.rs_eq 2 _ r hr (Int.ofNat m) (by show Int.ofNat (3 * m + r) = Int.ofNat r + Int.ofNat (3 * m); exact congrArg Int.ofNat (Nat.add_comm _ _))
  rw [h, a2] at a1
  exact hr0 a1

theorem Y1_ne (m r : Nat) (hr : r ≤ 2) (hr0 : r ≠ 0) :
    sumK ZZ (Iso11T3w.Qv (3 * m + r) one) (box4 (36 * (3 * m + r))) = 0 :=
  (sumK_ext ZZ _ (fun _ => ZZ.zero) (fun y => by
    unfold Iso11T3w.Qv
    exact ite_neg' _ _ (fun h => not3 _ m r hr hr0 h)) _).trans (HeckePrime.zsumR ZZ _)

theorem YA_ne (m r : Nat) (hr : r ≤ 2) (hr0 : r ≠ 0) :
    sumK ZZ (Iso11R3w.Qv (3 * m + r) one) (box4 (360 * (3 * m + r))) = 0 :=
  (sumK_ext ZZ _ (fun _ => ZZ.zero) (fun y => by
    unfold Iso11R3w.Qv
    exact ite_neg' _ _ (fun h => not3 _ m r hr hr0 h)) _).trans (HeckePrime.zsumR ZZ _)

theorem div_iff (u : Int) (m : Nat) : (3 * u = Int.ofNat (3 * m)) → u = Int.ofNat m := fun h => Iso11T3a.cancel3 u (Int.ofNat m) h

set_option maxHeartbeats 0 in
theorem Y1_0 (m : Nat) : sumK ZZ (Iso11T3w.Qv (3 * m) one) (box4 (36 * (3 * m))) = S1 m := by
  have p : sumK ZZ (Iso11T3w.Qv (3 * m) one) (box4 (36 * (3 * m))) = sumK ZZ (R1 m) (box4 (36 * (3 * m))) :=
    sumK_ext ZZ _ _ (fun y => by
      unfold Iso11T3w.Qv R1
      by_cases h : qn y = Int.ofNat m
      · rw [ite_pos' _ _ h, ite_pos' _ _ (show 3 * Iso11T3c.qn y = Int.ofNat (3 * m) by
          show 3 * qn y = Int.ofNat (3 * m); rw [h] <;> rfl)] <;> rfl
      · rw [ite_neg' _ _ h, ite_neg' _ _ (fun (h' : 3 * Iso11T3c.qn y = Int.ofNat (3 * m)) => h (div_iff _ m h'))]) _
  rw [p]
  exact R1_ext m _ _ (Nat.le_trans (le_mul 12 108 m (cle _ _ rfl)) (Nat.le_of_eq (by lib_nat))) (le_mul 12 192 m (cle _ _ rfl))

set_option maxHeartbeats 0 in
theorem YA_0 (m : Nat) : sumK ZZ (Iso11R3w.Qv (3 * m) one) (box4 (360 * (3 * m))) = SA m := by
  have p : sumK ZZ (Iso11R3w.Qv (3 * m) one) (box4 (360 * (3 * m))) = sumK ZZ (RA m) (box4 (360 * (3 * m))) :=
    sumK_ext ZZ _ _ (fun y => by
      unfold Iso11R3w.Qv RA
      by_cases h : qA4 y = Int.ofNat m
      · rw [ite_pos' _ _ h, ite_pos' _ _ (show 3 * Iso11R3c.qa y = Int.ofNat (3 * m) by
          show 3 * qA4 y = Int.ofNat (3 * m); rw [h] <;> rfl)] <;> rfl
      · rw [ite_neg' _ _ h, ite_neg' _ _ (fun (h' : 3 * Iso11R3c.qa y = Int.ofNat (3 * m)) => h (div_iff _ m h'))]) _
  rw [p]
  exact RA_ext m _ _ (Nat.le_trans (le_mul 120 1080 m (cle _ _ rfl)) (Nat.le_of_eq (by lib_nat))) (le_mul 120 192 m (cle _ _ rfl))

/-- the combined relation before the residue split. -/
theorem comb (n : Nat) :
    4 * a (3 * n) + 3 * (sumK ZZ (Iso11T3w.Qv n one) (box4 (36 * n)) - sumK ZZ (Iso11R3w.Qv n one) (box4 (360 * n))) =
      4 * (-a n) := by
  have r1 := row1 n
  have r2 := row2 n
  have f3 := e1a (3 * n)
  have f1 := e1a n
  generalize sumK ZZ (Iso11T3w.Qv n one) (box4 (36 * n)) = y1 at r1 ⊢
  generalize sumK ZZ (Iso11R3w.Qv n one) (box4 (360 * n)) = ya at r2 ⊢
  rw [f3] at r1
  rw [f1] at r1 r2
  generalize SA (3 * n) = u at r1 r2
  generalize SA n = t at r1 r2
  generalize a (3 * n) = x at r1 ⊢
  generalize a n = z at r1 r2 ⊢
  calc 4 * x + 3 * (y1 - ya) = (u + 4 * x + 3 * y1) - (u + 3 * ya) := by lib_int
    _ = (t + 4 * z + (t + 4 * z) + t + t) - (t + (t + 4 * z) + (t + 4 * z) + (t + 4 * z)) := by rw [r1, r2]
    _ = 4 * (-z) := by lib_int

/-- **T₃, 3 ∤ n: a(3n) = −a(n).** -/
theorem t3_ne (m r : Nat) (hr : r ≤ 2) (hr0 : r ≠ 0) : a (3 * (3 * m + r)) = -a (3 * m + r) := by
  have c := comb (3 * m + r)
  rw [Y1_ne m r hr hr0, YA_ne m r hr hr0] at c
  apply four_cancel
  calc 4 * a (3 * (3 * m + r)) = 4 * a (3 * (3 * m + r)) + 3 * (0 - 0) := by lib_int
    _ = 4 * (-a (3 * m + r)) := c

/-- **T₃, n = 3m: a(9m) + 3 a(m) = −a(3m).** -/
theorem t3_0 (m : Nat) : a (3 * (3 * m)) + 3 * a m = -a (3 * m) := by
  have c := comb (3 * m)
  rw [Y1_0 m, YA_0 m, e1a m] at c
  apply four_cancel
  calc 4 * (a (3 * (3 * m)) + 3 * a m) = 4 * a (3 * (3 * m)) + 3 * (SA m + 4 * a m - SA m) := by lib_int
    _ = 4 * (-a (3 * m)) := c

end Iso11T3z

#print axioms Iso11T3z.div_iff
#print axioms Iso11T3z.row1
#print axioms Iso11T3z.row2
#print axioms Iso11T3z.not3
#print axioms Iso11T3z.Y1_ne
#print axioms Iso11T3z.YA_ne
#print axioms Iso11T3z.Y1_0
#print axioms Iso11T3z.YA_0
#print axioms Iso11T3z.comb
#print axioms Iso11T3z.t3_ne
#print axioms Iso11T3z.t3_0
