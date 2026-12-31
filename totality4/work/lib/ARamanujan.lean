/-
  lib/ARamanujan.lean — T46 shared library (G2623–G2624, for agent1 (Ramanujan–Petersson bound for every n) / agent2):
    natAbs_add_le'   |a + b| ≤ |a| + |b|                                (own proof, Nat form)
    add_bound        x² ≤ A²P, y² ≤ B²P ⇒ (x + y)² ≤ (A + B)²P          (Nat)
    v_split          V_{m+2} = W_{m+2} + p V_m,  W_{m+2} = 2V_{m+2} − t V_{m+1}
    w_bound          t² + D = 4p ⇒ |2V_{m+1} − tV_m|² ≤ 4 p^{m+1}      (from LibABound.four_normV)
    v_ram            t² + D = 4p ⇒ |V_m(t, p)|² ≤ (m + 1)² p^m           (Deligne-type bound for Hecke sequences)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ABound
import lib.Thue
import lib.TwoSqUniq

namespace LibARamanujan
open LibInt LibAVPoly LibAWeil LibABound LibNormPiA

theorem natAbs_add_le' : ∀ a b : Int, (a + b).natAbs ≤ a.natAbs + b.natAbs
  | Int.ofNat m, Int.ofNat n => Nat.le_refl _
  | Int.negSucc m, Int.negSucc n => by
    show (Int.negSucc (Nat.succ (m + n))).natAbs ≤ (m + 1) + (n + 1)
    show m + n + 1 + 1 ≤ (m + 1) + (n + 1)
    rw [show m + n + 1 + 1 = (m + 1) + (n + 1) by lib_nat]; exact Nat.le_refl _
  | Int.ofNat m, Int.negSucc n => by
    have e : Int.ofNat m + Int.negSucc n = (m : Int) - ((n + 1 : Nat) : Int) := by
      show (m : Int) + -((n + 1 : Nat) : Int) = _; lib_int
    rw [e]
    exact LibThue.natAbs_sub_le (Nat.le_add_right m (n + 1)) (Nat.le_add_left (n + 1) m)
  | Int.negSucc m, Int.ofNat n => by
    have e : Int.negSucc m + Int.ofNat n = (n : Int) - ((m + 1 : Nat) : Int) := by
      show -((m + 1 : Nat) : Int) + (n : Int) = _; lib_int
    rw [e]
    exact LibThue.natAbs_sub_le (Nat.le_add_left n (m + 1)) (Nat.le_add_right (m + 1) n)

theorem add_bound {x y A B P : Nat} (hx : x * x ≤ A * A * P) (hy : y * y ≤ B * B * P) :
    (x + y) * (x + y) ≤ (A + B) * (A + B) * P := by
  have hxy : x * y ≤ A * B * P := by
    apply LibTwoSqUniq.le_of_sq_le
    have h := Nat.mul_le_mul hx hy
    rw [show x * y * (x * y) = x * x * (y * y) by lib_nat, show A * B * P * (A * B * P) = A * A * P * (B * B * P) by lib_nat]
    exact h
  have e1 : (x + y) * (x + y) = x * x + (x * y + x * y) + y * y := by lib_nat
  have e2 : (A + B) * (A + B) * P = A * A * P + (A * B * P + A * B * P) + B * B * P := by lib_nat
  rw [e1, e2]
  exact Nat.add_le_add (Nat.add_le_add hx (Nat.add_le_add hxy hxy)) hy

theorem v_split (t p : Int) (m : Nat) :
    V t p (m + 2) = (2 * V t p (m + 2) - t * V t p (m + 1)) + p * V t p m := by
  have e : V t p (m + 2) = t * V t p (m + 1) - p * V t p m := rfl
  have h : (2 * V t p (m + 2) - t * V t p (m + 1)) + p * V t p m = V t p (m + 2) := by
    rw [e]; generalize V t p (m + 1) = A; generalize V t p m = B; lib_int
  exact h.symm

theorem natAbs_mul_self' (a : Int) : ((a.natAbs * a.natAbs : Nat) : Int) = a * a := Int.natAbs_mul_self

theorem powZ_cast (P : Nat) : ∀ m, powZ (P : Int) m = ((P ^ m : Nat) : Int)
  | 0 => rfl
  | m + 1 => by
    show (P : Int) * powZ (P : Int) m = ((P ^ m * P : Nat) : Int)
    rw [powZ_cast P m]; show ((P * P ^ m : Nat) : Int) = _; rw [Nat.mul_comm]

/-- **The Lucas trace bound.** -/
theorem w_bound (t : Int) (P D : Nat) (hD : 4 * (P : Int) - t * t = (D : Int)) (m : Nat) :
    (2 * V t (P : Int) (m + 1) - t * V t (P : Int) m).natAbs * (2 * V t (P : Int) (m + 1) - t * V t (P : Int) m).natAbs
      ≤ 2 * 2 * P ^ (m + 1) := by
  have h := four_normV t (P : Int) m
  rw [hD, powZ_cast] at h
  generalize 2 * V t (P : Int) (m + 1) - t * V t (P : Int) m = w at h ⊢
  generalize V t (P : Int) m = v at h
  rw [← natAbs_mul_self' w, ← natAbs_mul_self' v] at h
  have h' : w.natAbs * w.natAbs + D * (v.natAbs * v.natAbs) = 2 * 2 * P ^ (m + 1) := by
    have h2 : ((w.natAbs * w.natAbs + D * (v.natAbs * v.natAbs) : Nat) : Int) = ((2 * 2 * P ^ (m + 1) : Nat) : Int) := by
      show ((w.natAbs * w.natAbs : Nat) : Int) + (D : Int) * ((v.natAbs * v.natAbs : Nat) : Int) =
        (2 : Int) * 2 * ((P ^ (m + 1) : Nat) : Int)
      rw [h]; generalize ((P ^ (m + 1) : Nat) : Int) = X; lib_int
    exact Int.ofNat.inj h2
  rw [← h']
  exact Nat.le_add_right _ _

/-- **Deligne-type bound for Hecke sequences.** -/
theorem v_ram (t : Int) (P D : Nat) (hD : 4 * (P : Int) - t * t = (D : Int)) :
    ∀ m, (V t (P : Int) m).natAbs * (V t (P : Int) m).natAbs ≤ (m + 1) * (m + 1) * P ^ m
  | 0 => Nat.le_refl 1
  | 1 => by
    have h : t.natAbs * t.natAbs + D = 2 * 2 * P := by
      have h2 : ((t.natAbs * t.natAbs + D : Nat) : Int) = ((2 * 2 * P : Nat) : Int) := by
        show ((t.natAbs * t.natAbs : Nat) : Int) + (D : Int) = _
        rw [natAbs_mul_self', ← hD]; show _ = 2 * 2 * (P : Int); lib_int
      exact Int.ofNat.inj h2
    show t.natAbs * t.natAbs ≤ (1 + 1) * (1 + 1) * P ^ 1
    rw [show (1 + 1) * (1 + 1) * P ^ 1 = 2 * 2 * P by rw [Nat.pow_succ, Nat.pow_zero, Nat.one_mul], ← h]
    exact Nat.le_add_right _ _
  | m + 2 => by
    have hW := w_bound t P D hD (m + 1)
    have hV := v_ram t P D hD m
    rw [v_split]
    generalize hw : 2 * V t (P : Int) (m + 1 + 1) - t * V t (P : Int) (m + 1) = w at hW
    have hy : (P * (V t (P : Int) m).natAbs) * (P * (V t (P : Int) m).natAbs) ≤ (m + 1) * (m + 1) * P ^ (m + 2) := by
      rw [show P * (V t (P : Int) m).natAbs * (P * (V t (P : Int) m).natAbs) =
        P * P * ((V t (P : Int) m).natAbs * (V t (P : Int) m).natAbs) by lib_nat,
        show (m + 1) * (m + 1) * P ^ (m + 2) = P * P * ((m + 1) * (m + 1) * P ^ m) by
          rw [show P ^ (m + 2) = P ^ m * P * P from rfl]; lib_nat]
      exact Nat.mul_le_mul_left _ hV
    have hW' : w.natAbs * w.natAbs ≤ 2 * 2 * P ^ (m + 2) := hW
    have hsum := add_bound hW' hy
    have htri : (w + (P : Int) * V t (P : Int) m).natAbs ≤ w.natAbs + P * (V t (P : Int) m).natAbs := by
      have := natAbs_add_le' w ((P : Int) * V t (P : Int) m)
      rw [natAbs_mul] at this; exact this
    have hsq := Nat.mul_le_mul htri htri
    rw [show (m + 2 + 1) * (m + 2 + 1) = (2 + (m + 1)) * (2 + (m + 1)) by lib_nat]
    exact Nat.le_trans hsq hsum

end LibARamanujan

#print axioms LibARamanujan.natAbs_add_le'
#print axioms LibARamanujan.add_bound
#print axioms LibARamanujan.v_split
#print axioms LibARamanujan.powZ_cast
#print axioms LibARamanujan.w_bound
#print axioms LibARamanujan.v_ram

#print axioms LibARamanujan.natAbs_mul_self'
