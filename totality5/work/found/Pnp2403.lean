/-
  T330 piece 2403. found/Pnp2403 -- the step bound of the universal verifier is a polynomial of degree k + 3
  (cell 3, step (S0')).

  tb_core (atoms): with n + 1 <= R, W <= R, T <= R and P <= (K + 1)(1 R (7n + 12) + 4), the front bound plus the back
  bound bB (Pnp2401, written in n and W) is at most (16K + 3790) Q with Q = (n + 1)^2 R. Every term is bounded by a
  multiple of R, (n + 1) R, (n + 1)^2 or Q through small monotone steps, so no large identity is needed.
  pow_mono_base, pow_succ_le: n^j <= (n + 1)^j and (n + 1)^j <= 2^j n^j + 1. time_true / time_false: on the two branches
  of u_run (Pnp2402) the number of steps is at most (16k + 3790)(n + 1)^(k+3) <= pw a c (k + 3) n with
  a = (16k + 3790) 2^(k+3) and c = 16k + 3790.
    * g1-g7, q_base, q_S, q_V, q_t1, q_t4, q_t5, q_t6, q_t7, q_back, q_front, tb_core, pow_mono_base, one_pow',
      mul_pow', pow_succ_le, one_mul', pow_ge, pow_k3, time_true, time_false, time_pw.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2402
import lib.Semi

namespace Found.Pnp2403

set_option autoImplicit false

open Found.Pnp4 (enc)
open Found.Pnp2391 (powB)
open Found.Pnp2401 (bB)
open Found.Pnp2402 (fB)

theorem g1 (c d A R : Nat) : c * A * A * (d * R) = (c * d) * (A * A * R) := by lib_nat

theorem g2 (c d A R : Nat) : c * A * (d * R) = (c * d) * (A * R) := by lib_nat

theorem g3 (a b c d e f R Q : Nat) :
    a * R + b * Q + c * R + (d * Q + e * Q + f * R) + 1 = (a + c + f) * R + (b + d + e) * Q + 1 := by lib_nat

theorem g4 (g h Q : Nat) : g * Q + h * Q + Q = (g + h + 1) * Q := by lib_nat

theorem g5 (K a b Q : Nat) : (16 * K + a) * Q + b * Q = (16 * K + (a + b)) * Q := by lib_nat

theorem g6 (c d R : Nat) : c * (d * R) = (c * d) * R := by lib_nat

theorem q_base (n R Q : Nat) (hAR : n + 1 <= R) (hQ : Q = (n + 1) * (n + 1) * R) :
    R <= Q /\ (n + 1) * R <= Q /\ (n + 1) * (n + 1) <= Q /\ 1 <= Q /\ 1 <= R /\ n <= R := by
  have hA1 : 1 <= n + 1 := Nat.succ_le_succ (Nat.zero_le n)
  have hR1 : 1 <= R := Nat.le_trans hA1 hAR
  have RQ : R <= Q := by
    rw [hQ]
    have h := Nat.mul_le_mul (Nat.mul_le_mul hA1 hA1) (Nat.le_refl R)
    have e : 1 * 1 * R = R := by lib_nat
    rw [e] at h
    exact h
  have ARQ : (n + 1) * R <= Q := by
    rw [hQ]
    have h := Nat.mul_le_mul (Nat.mul_le_mul hA1 (Nat.le_refl (n + 1))) (Nat.le_refl R)
    have e : 1 * (n + 1) * R = (n + 1) * R := by lib_nat
    rw [e] at h
    exact h
  have AAQ : (n + 1) * (n + 1) <= Q := by
    rw [hQ]
    have h := Nat.mul_le_mul (Nat.le_refl ((n + 1) * (n + 1))) hR1
    have e : (n + 1) * (n + 1) * 1 = (n + 1) * (n + 1) := by lib_nat
    rw [e] at h
    exact h
  exact ⟨RQ, ARQ, AAQ, Nat.le_trans hR1 RQ, hR1, Nat.le_trans (Nat.le_succ n) hAR⟩

theorem q_S (n W R : Nat) (hR1 : 1 <= R) (hnR : n <= R) (hW : W <= R) : n + n + (W + 2) <= 5 * R := by
  have h2 : 2 <= 2 * R := Nat.mul_le_mul_left 2 hR1
  have h := Nat.add_le_add (Nat.add_le_add hnR hnR) (Nat.add_le_add hW h2)
  have e : R + R + (R + 2 * R) = 5 * R := by lib_nat
  rw [e] at h
  exact h

theorem q_V (n W R : Nat) (hR1 : 1 <= R) (hnR : n <= R) (hW : W <= R) : 4 * W + 2 * n + 5 <= 11 * R := by
  have h5 : 5 <= 5 * R := Nat.mul_le_mul_left 5 hR1
  have h := Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 hW) (Nat.mul_le_mul_left 2 hnR)) h5
  have e : 4 * R + 2 * R + 5 * R = 11 * R := by lib_nat
  rw [e] at h
  exact h

theorem q_t1 (n W R : Nat) (hR1 : 1 <= R) (hnR : n <= R) (hW : W <= R) :
    12 * (n + n + (W + 2)) + 13 * n + 11 + (10 * n + 4) <= 98 * R := by
  have h11 : 15 <= 15 * R := Nat.mul_le_mul_left 15 hR1
  have h := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 (q_S n W R hR1 hnR hW))
    (Nat.mul_le_mul_left 13 hnR)) (Nat.mul_le_mul_left 10 hnR)) h11
  have e1 : 12 * (n + n + (W + 2)) + 13 * n + 11 + (10 * n + 4) = 12 * (n + n + (W + 2)) + 13 * n + 10 * n + 15 := by
    lib_nat
  have e2 : 12 * (5 * R) + 13 * R + 10 * R + 15 * R = 98 * R := by lib_nat
  rw [e1]
  rw [e2] at h
  exact h

theorem q_t4 (n Q : Nat) (AAQ : (n + 1) * (n + 1) <= Q) : (n + 2) * (39 * n + 30) <= 78 * Q := by
  have a : n + 2 <= 2 * (n + 1) := by
    have e : 2 * (n + 1) = n + 2 + n := by lib_nat
    rw [e]
    exact Nat.le_add_right _ _
  have b : 39 * n + 30 <= 39 * (n + 1) := by
    have e : 39 * (n + 1) = 39 * n + 30 + 9 := by lib_nat
    rw [e]
    exact Nat.le_add_right _ _
  have h := Nat.mul_le_mul a b
  have e : 2 * (n + 1) * (39 * (n + 1)) = 78 * ((n + 1) * (n + 1)) := by lib_nat
  rw [e] at h
  exact Nat.le_trans h (Nat.mul_le_mul_left 78 AAQ)

theorem q_t5 (n W R : Nat) (hR1 : 1 <= R) (hnR : n <= R) (hW : W <= R) : 50 * ((n + n + (W + 2)) + 1) <= 300 * R := by
  have h := Nat.mul_le_mul_left 50 (Nat.add_le_add (q_S n W R hR1 hnR hW) hR1)
  have e : 50 * (5 * R + R) = 300 * R := by lib_nat
  rw [e] at h
  exact h

theorem q_t6 (n W R Q : Nat) (hV : 4 * W + 2 * n + 5 <= 11 * R) (hQ : Q = (n + 1) * (n + 1) * R) :
    24 * (n + 1) * (n + 1) * (4 * W + 2 * n + 5) <= 264 * Q := by
  have h := Nat.mul_le_mul_left (24 * (n + 1) * (n + 1)) hV
  rw [g1 24 11 (n + 1) R, ← hQ] at h
  exact h

theorem q_t7 (n W R Q : Nat) (hV : 4 * W + 2 * n + 5 <= 11 * R) (ARQ : (n + 1) * R <= Q) :
    68 * (n + 1) * (4 * W + 2 * n + 5) <= 748 * Q := by
  have h := Nat.mul_le_mul_left (68 * (n + 1)) hV
  rw [g2 68 11 (n + 1) R] at h
  exact Nat.le_trans h (Nat.mul_le_mul_left 748 ARQ)

theorem q_back (n W R Q : Nat) (hAR : n + 1 <= R) (hW : W <= R) (hQ : Q = (n + 1) * (n + 1) * R) :
    12 * (n + n + (W + 2)) + 13 * n + 11 + (10 * n + 4) + (n + 2) * (39 * n + 30) + 50 * ((n + n + (W + 2)) + 1) + (24 * (n + 1) * (n + 1) * (4 * W + 2 * n + 5) + 68 * (n + 1) * (4 * W + 2 * n + 5) + 204 * (4 * W + 2 * n + 5)) + 1 <= 3733 * Q := by
  obtain ⟨RQ, ARQ, AAQ, h1Q, hR1, hnR⟩ := q_base n R Q hAR hQ
  have hV := q_V n W R hR1 hnR hW
  have t8 : 204 * (4 * W + 2 * n + 5) <= 2244 * R := by
    have h := Nat.mul_le_mul_left 204 hV
    rw [g6 204 11 R] at h
    exact h
  have s := Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (q_t1 n W R hR1 hnR hW)
    (q_t4 n Q AAQ)) (q_t5 n W R hR1 hnR hW)) (Nat.add_le_add (Nat.add_le_add (q_t6 n W R Q hV hQ) (q_t7 n W R Q hV ARQ))
    t8)) 1
  have r := Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2642 RQ) (Nat.le_refl (1090 * Q))) h1Q
  rw [g3 98 78 300 264 748 2244 R Q] at s
  rw [g4 2642 1090 Q] at r
  exact Nat.le_trans s r

theorem q_front (n R K P T Q : Nat) (hAR : n + 1 <= R) (hT : T <= R) (hP : P <= (K + 1) * (1 * R * (7 * n + 12) + 4))
    (hQ : Q = (n + 1) * (n + 1) * R) : 19 * n + 14 + P + 7 * T + 1 <= (16 * K + 57) * Q := by
  obtain ⟨RQ, ARQ, _, h1Q, hR1, hnR⟩ := q_base n R Q hAR hQ
  have f1 : 19 * n + 14 <= 33 * R := by
    have h14 : 14 <= 14 * R := Nat.mul_le_mul_left 14 hR1
    have h := Nat.add_le_add (Nat.mul_le_mul_left 19 hnR) h14
    have e : 19 * R + 14 * R = 33 * R := by lib_nat
    rw [e] at h
    exact h
  have h1AR : 1 <= (n + 1) * R := Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le n)) hR1
  have a : 1 * R * (7 * n + 12) <= 12 * ((n + 1) * R) := by
    have b : 7 * n + 12 <= 12 * (n + 1) := by
      have e : 12 * (n + 1) = 7 * n + 12 + 5 * n := by lib_nat
      rw [e]
      exact Nat.le_add_right _ _
    have h := Nat.mul_le_mul_left (1 * R) b
    have e : 1 * R * (12 * (n + 1)) = 12 * ((n + 1) * R) := by lib_nat
    rw [e] at h
    exact h
  have d := Nat.add_le_add a (Nat.mul_le_mul_left 4 h1AR)
  have e : 12 * ((n + 1) * R) + 4 * ((n + 1) * R) = 16 * ((n + 1) * R) := by lib_nat
  rw [e] at d
  have f2 : P <= (K + 1) * (16 * Q) :=
    Nat.le_trans hP (Nat.mul_le_mul_left (K + 1) (Nat.le_trans d (Nat.mul_le_mul_left 16 ARQ)))
  have s := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 33 RQ) f2)
    (Nat.mul_le_mul_left 7 (Nat.le_trans hT RQ))) h1Q
  have e2 : 33 * Q + (K + 1) * (16 * Q) + 7 * Q + Q = (16 * K + 57) * Q := by lib_nat
  rw [e2] at s
  exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right f1 P) (7 * T)) 1) s

theorem tb_core (n W R K P T Q : Nat) (hAR : n + 1 <= R) (hW : W <= R) (hT : T <= R)
    (hP : P <= (K + 1) * (1 * R * (7 * n + 12) + 4)) (hQ : Q = (n + 1) * (n + 1) * R) :
    (19 * n + 14 + P + 7 * T + 1) + (12 * (n + n + (W + 2)) + 13 * n + 11 + (10 * n + 4) + (n + 2) * (39 * n + 30) + 50 * ((n + n + (W + 2)) + 1) + (24 * (n + 1) * (n + 1) * (4 * W + 2 * n + 5) + 68 * (n + 1) * (4 * W + 2 * n + 5) + 204 * (4 * W + 2 * n + 5)) + 1) <= (16 * K + 3790) * Q := by
  have h := Nat.add_le_add (q_front n R K P T Q hAR hT hP hQ) (q_back n W R Q hAR hW hQ)
  rw [g5 K 57 3733 Q] at h
  exact h

theorem pow_mono_base (a b : Nat) (h : a <= b) : forall j : Nat, a ^ j <= b ^ j
  | 0 => Nat.le_refl 1
  | j + 1 => Nat.mul_le_mul (pow_mono_base a b h j) h

theorem one_pow' : forall j : Nat, 1 ^ j = 1
  | 0 => rfl
  | j + 1 => by
    show 1 ^ j * 1 = 1
    rw [one_pow' j]

theorem mul_pow' (a b : Nat) : forall j : Nat, (a * b) ^ j = a ^ j * b ^ j
  | 0 => rfl
  | j + 1 => by
    show (a * b) ^ j * (a * b) = a ^ j * a * (b ^ j * b)
    rw [mul_pow' a b j]
    lib_nat

theorem pow_succ_le (n j : Nat) : (n + 1) ^ j <= 2 ^ j * n ^ j + 1 := by
  cases n with
  | zero =>
    rw [Nat.zero_add, one_pow']
    exact Nat.le_add_left 1 _
  | succ m =>
    have a : m + 1 + 1 <= 2 * (m + 1) := by
      have e : 2 * (m + 1) = m + 1 + 1 + m := by lib_nat
      rw [e]
      exact Nat.le_add_right _ _
    have h := pow_mono_base _ _ a j
    rw [mul_pow'] at h
    exact Nat.le_trans h (Nat.le_add_right _ 1)

theorem one_mul' (x : Nat) : 1 * x = x := by lib_nat

theorem pow_ge (n k : Nat) : n + 1 <= (n + 1) ^ (k + 1) := by
  obtain ⟨q, hq⟩ := Found.Pnp2399.pow_pos n k
  show n + 1 <= (n + 1) ^ k * (n + 1)
  rw [hq]
  have e : (q + 1) * (n + 1) = n + 1 + q * (n + 1) := by lib_nat
  rw [e]
  exact Nat.le_add_right _ _

theorem pow_k3 (n k : Nat) : (n + 1) ^ (k + 3) = (n + 1) * (n + 1) * (n + 1) ^ (k + 1) := by
  show (n + 1) ^ (k + 1) * (n + 1) * (n + 1) = (n + 1) * (n + 1) * (n + 1) ^ (k + 1)
  lib_nat

theorem time_true (k : Nat) (z w' : List Bool) (hb : Nat.ble w'.length (1 * z.length ^ (k + 1)) = true) :
    fB k z.length + bB z w' <= (16 * k + 3790) * (z.length + 1) ^ (k + 3) := by
  have hnn : 1 * z.length ^ (k + 1) <= (z.length + 1) ^ (k + 1) := by
    rw [one_mul']
    exact pow_mono_base _ _ (Nat.le_succ _) (k + 1)
  have hW : w'.length <= (z.length + 1) ^ (k + 1) := Nat.le_trans (Found.Pnp2367.ble_le _ _ hb) hnn
  have hP : powB (k + 1) 1 z.length <= (k + 1) * (1 * (z.length + 1) ^ (k + 1) * (7 * z.length + 12) + 4) :=
    Found.Pnp2399.powB_le z.length (k + 1) 1
  show 19 * z.length + 14 + powB (k + 1) 1 z.length + 7 * (1 * z.length ^ (k + 1)) + 1 + bB z w' <= _
  unfold bB
  rw [Found.Pnp2377.len_enc]
  exact tb_core z.length w'.length ((z.length + 1) ^ (k + 1)) k _ _ _ (pow_ge z.length k) hW hnn hP (pow_k3 z.length k)

theorem time_false (k n : Nat) : fB k n <= (16 * k + 3790) * (n + 1) ^ (k + 3) := by
  have hnn : 1 * n ^ (k + 1) <= (n + 1) ^ (k + 1) := by
    rw [one_mul']
    exact pow_mono_base _ _ (Nat.le_succ _) (k + 1)
  have h := q_front n ((n + 1) ^ (k + 1)) k _ _ _ (pow_ge n k) hnn (Found.Pnp2399.powB_le n (k + 1) 1) (pow_k3 n k)
  exact Nat.le_trans h (Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.le_trans (Nat.le_refl 57)
    (Nat.le_add_right 57 3733)) (16 * k)))

theorem g7 (C X Y : Nat) : C * (X * Y + 1) = C * X * Y + C := by lib_nat

theorem time_pw (k n : Nat) : (16 * k + 3790) * (n + 1) ^ (k + 3) <=
    Found.Pnp2337.pw ((16 * k + 3790) * 2 ^ (k + 3)) (16 * k + 3790) (k + 3) n := by
  have h := Nat.mul_le_mul_left (16 * k + 3790) (pow_succ_le n (k + 3))
  rw [g7 (16 * k + 3790) (2 ^ (k + 3)) (n ^ (k + 3))] at h
  exact h

end Found.Pnp2403

#print axioms Found.Pnp2403.g1
#print axioms Found.Pnp2403.g2
#print axioms Found.Pnp2403.g3
#print axioms Found.Pnp2403.g4
#print axioms Found.Pnp2403.g5
#print axioms Found.Pnp2403.g6
#print axioms Found.Pnp2403.q_base
#print axioms Found.Pnp2403.q_S
#print axioms Found.Pnp2403.q_V
#print axioms Found.Pnp2403.q_t1
#print axioms Found.Pnp2403.q_t4
#print axioms Found.Pnp2403.q_t5
#print axioms Found.Pnp2403.q_t6
#print axioms Found.Pnp2403.q_t7
#print axioms Found.Pnp2403.q_back
#print axioms Found.Pnp2403.q_front
#print axioms Found.Pnp2403.tb_core
#print axioms Found.Pnp2403.pow_mono_base
#print axioms Found.Pnp2403.one_pow'
#print axioms Found.Pnp2403.mul_pow'
#print axioms Found.Pnp2403.pow_succ_le
#print axioms Found.Pnp2403.one_mul'
#print axioms Found.Pnp2403.pow_ge
#print axioms Found.Pnp2403.pow_k3
#print axioms Found.Pnp2403.time_true
#print axioms Found.Pnp2403.time_false
#print axioms Found.Pnp2403.g7
#print axioms Found.Pnp2403.time_pw
