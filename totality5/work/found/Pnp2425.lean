/-
  T330 piece 2425. found/Pnp2425 -- the time of the diagonal decider (cell 3, step (S0')).

  g_time: the step bound gB k z w of the diagonal decider (Pnp2424.g_run) is at most pw (aG k) (cG k) (k + 4) |z|,
  for every witness w. The prologue is linear in |z|, the end test on enc z [] is bounded through the header length
  |c| <= |z| (Pnp2400.takeR_len) and Pnp2399.powB_le, the scan on the end case through Pnp2419.sc_poly (the end
  bit gives 2^(Rof k c) <= |z|, Pnp2408.pow_half), and the universal verifier by Pnp2403.time_true/time_false; all
  of these are bounded by multiples of Q = (2|z|+2)^(k+3), and Q <= 2^(k+3) (2^(k+3) |z|^(k+3) + 1).
    * pow_up, e_lin, e_none, p_bound, end_lin, non_lin, gp_lin, BK, GK, aG, cG, tot, q_pw, pw_up, g_time.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2424
import lib.Semi

namespace Found.Pnp2425

set_option autoImplicit false

open Found.Pnp4 (enc)
open Found.Pnp2337 (pw)
open Found.Pnp2391 (powB)
open Found.Pnp2403 (pow_mono_base one_mul' pow_ge g6 g7 mul_pow' pow_succ_le)
open Found.Pnp2409 (eB endB Rof)
open Found.Pnp2413 (uBd le_split)
open Found.Pnp2419 (CS sc_poly)
open Found.Pnp2420 (gpB)
open Found.Pnp2423 (gEnd)
open Found.Pnp2424 (gB)

theorem pow_up (X m : Nat) (h : 1 <= X) : forall d : Nat, X ^ m <= X ^ (m + d)
  | 0 => Nat.le_refl _
  | d + 1 => by
    have ih := pow_up X m h d
    show X ^ m <= X ^ (m + d) * X
    exact Nat.le_trans ih (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ h))

theorem e_lin (n c P Y Q K : Nat) (hc : c <= n) (hX : 2 * n + 2 <= Q) (hY : Y <= Q) (hP : P <= K * Q) :
    12 * (2 * n + (0 + 1 + 1)) + 13 * n + 11 + (3 * n + 1) + (10 * n + 4) + (4 * c + 2) + P + (3 * (1 * Y) + 1) +
      (3 * (2 * c + 1) + 1) + 2 + (7 * n + 5 * (2 * c + 1 + 1 * Y + 2) + 3) + 1 <= (58 + K) * Q := by
  obtain ⟨d, hd⟩ := le_split c n hc
  subst hd
  have e : 12 * (2 * (d + c) + (0 + 1 + 1)) + 13 * (d + c) + 11 + (3 * (d + c) + 1) + (10 * (d + c) + 4) + (4 * c + 2) + P +
      (3 * (1 * Y) + 1) + (3 * (2 * c + 1) + 1) + 2 + (7 * (d + c) + 5 * (2 * c + 1 + 1 * Y + 2) + 3) + 1 +
      (23 * c + 43 * d + 32) = 50 * (2 * (d + c) + 2) + 8 * Y + P := by lib_nat
  have h2 : 50 * (2 * (d + c) + 2) + 8 * Y + P <= 50 * Q + 8 * Q + K * Q :=
    Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 50 hX) (Nat.mul_le_mul_left 8 hY)) hP
  have e2 : 50 * Q + 8 * Q + K * Q = (58 + K) * Q := by lib_nat
  rw [e2] at h2
  exact Nat.le_trans (Nat.le.intro e) h2

theorem e_none (n Q K : Nat) (hX : 2 * n + 2 <= Q) :
    12 * (2 * n + (0 + 1 + 1)) + 13 * n + 11 + (3 * n + 1) + (10 * n + 4) + 1 <= (58 + K) * Q := by
  have e : 12 * (2 * n + (0 + 1 + 1)) + 13 * n + 11 + (3 * n + 1) + (10 * n + 4) + 1 + 9 = 25 * (2 * n + 2) := by lib_nat
  exact Nat.le_trans (Nat.le.intro e) (Nat.le_trans (Nat.mul_le_mul_left 25 hX)
    (Nat.mul_le_mul_right Q (Nat.le_trans (Found.Pnp2367.ble_le 25 58 rfl) (Nat.le_add_right 58 K))))

theorem mA (A B c : Nat) : A * (c * B) = c * (A * B) := by lib_nat

theorem p_bound (k cl n : Nat) (hc : cl <= n) :
    powB (k + 1) 1 (2 * cl + 1) <= ((k + 1) * 23) * (2 * n + 2) ^ (k + 3) := by
  have h := Found.Pnp2399.powB_le (2 * cl + 1) (k + 1) 1
  have hX1 : 1 <= 2 * n + 2 := Nat.le_trans (Found.Pnp2367.ble_le 1 2 rfl) (Nat.le_add_left 2 (2 * n))
  obtain ⟨d, hd⟩ := le_split cl n hc
  have hL : 2 * cl + 1 + 1 <= 2 * n + 2 := by
    rw [hd]
    exact Nat.le.intro (show 2 * cl + 1 + 1 + 2 * d = 2 * (d + cl) + 2 by lib_nat)
  have h7 : 7 * (2 * cl + 1) + 12 <= 19 * (2 * n + 2) := by
    rw [hd]
    exact Nat.le.intro (show 7 * (2 * cl + 1) + 12 + (38 * d + 24 * cl + 19) = 19 * (2 * (d + cl) + 2) by lib_nat)
  have hZ := pow_mono_base _ _ hL (k + 1)
  have m1 : 1 * (2 * cl + 1 + 1) ^ (k + 1) * (7 * (2 * cl + 1) + 12) <= 19 * (2 * n + 2) ^ (k + 3) := by
    rw [one_mul']
    refine Nat.le_trans (Nat.mul_le_mul hZ h7) ?_
    rw [mA]
    exact Nat.mul_le_mul_left 19 (pow_up (2 * n + 2) (k + 2) hX1 1)
  have q1 : 1 <= (2 * n + 2) ^ (k + 3) := Nat.le_trans hX1 (pow_ge (2 * n + 1) (k + 2))
  have m2 : 1 * (2 * cl + 1 + 1) ^ (k + 1) * (7 * (2 * cl + 1) + 12) + 4 <= 23 * (2 * n + 2) ^ (k + 3) := by
    have a := Nat.add_le_add m1 (Nat.mul_le_mul_left 4 q1)
    have e : 19 * (2 * n + 2) ^ (k + 3) + 4 * (2 * n + 2) ^ (k + 3) = 23 * (2 * n + 2) ^ (k + 3) := by lib_nat
    rw [e] at a
    exact a
  refine Nat.le_trans h ?_
  have e : (k + 1) * 23 * (2 * n + 2) ^ (k + 3) = (k + 1) * (23 * (2 * n + 2) ^ (k + 3)) := (g6 _ _ _).symm
  rw [e]
  exact Nat.mul_le_mul_left (k + 1) m2

def BK (k : Nat) : Nat := 15 + CS k + (16 * k + 3790)

def GK (k : Nat) : Nat := 26 + 1 + (58 + (k + 1) * 23) + 1 + BK k

def aG (k : Nat) : Nat := GK k * 2 ^ (k + 3) * 2 ^ (k + 3)

def cG (k : Nat) : Nat := GK k * 2 ^ (k + 3)

theorem end_lin (n S Q C D : Nat) (hX : 2 * n + 2 <= Q) (hS : S <= C * Q) :
    1 + (10 * (2 * n + (0 + 1 + 1)) + 3) + 1 + S + 1 + 1 + 1 + 1 <= (15 + C + D) * Q := by
  have e : 1 + (10 * (2 * n + (0 + 1 + 1)) + 3) + 1 + S + 1 + 1 + 1 + 1 + (10 * n + 1) = 15 * (2 * n + 2) + S := by lib_nat
  have a : 15 * (2 * n + 2) + S <= 15 * Q + C * Q + D * Q :=
    Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left 15 hX) hS) (Nat.le_add_right _ _)
  have e2 : 15 * Q + C * Q + D * Q = (15 + C + D) * Q := by lib_nat
  rw [e2] at a
  exact Nat.le_trans (Nat.le.intro e) a

theorem non_lin (n U Q C D : Nat) (hX : 2 * n + 2 <= Q) (hU : U <= D * Q) : 1 + 1 + U <= (15 + C + D) * Q := by
  have h2 : 1 + 1 <= 15 * Q := Nat.le_trans (Nat.le.intro (show 1 + 1 + (30 * n + 28) = 15 * (2 * n + 2) by lib_nat))
    (Nat.mul_le_mul_left 15 hX)
  have a : 1 + 1 + U <= 15 * Q + C * Q + D * Q := Nat.add_le_add (Nat.le_trans h2 (Nat.le_add_right _ _)) hU
  have e2 : 15 * Q + C * Q + D * Q = (15 + C + D) * Q := by lib_nat
  rw [e2] at a
  exact a

theorem gp_lin (z : List Bool) (Q : Nat) (hX : 2 * z.length + 2 <= Q) : gpB z <= 26 * Q := by
  have e : gpB z + (z.length + 16) = 26 * (2 * z.length + 2) := by
    show 4 * z.length + 2 + (10 * z.length + 3) + (3 * z.length + 1) + (4 * z.length + 1) + 1 + 1 +
      (3 * (2 * z.length) + 1) + (10 * (2 * z.length + (0 + 1 + 1)) + 3) + (4 * z.length + 3) + (z.length + 16) = _
    lib_nat
  exact Nat.le_trans (Nat.le.intro e) (Nat.mul_le_mul_left 26 hX)

theorem tot (G E B Q K BKk : Nat) (h1 : 1 <= Q) (hG : G <= 26 * Q) (hE : E <= (58 + K) * Q) (hB : B <= BKk * Q) :
    G + 1 + E + 1 + B <= (26 + 1 + (58 + K) + 1 + BKk) * Q := by
  have a := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hG h1) hE) h1) hB
  have e : 26 * Q + Q + (58 + K) * Q + Q + BKk * Q = (26 + 1 + (58 + K) + 1 + BKk) * Q := by lib_nat
  rw [e] at a
  exact a

theorem q_pw (G k n : Nat) : G * (2 * n + 2) ^ (k + 3) <= pw (G * 2 ^ (k + 3) * 2 ^ (k + 3)) (G * 2 ^ (k + 3)) (k + 3) n := by
  have e : 2 * n + 2 = 2 * (n + 1) := by lib_nat
  rw [e, mul_pow', g6]
  refine Nat.le_trans (Nat.mul_le_mul_left _ (pow_succ_le n (k + 3))) ?_
  rw [g7]
  exact Nat.le_refl _

theorem pw_up (a c k : Nat) : forall n, pw a c (k + 3) n <= pw a c (k + 4) n
  | 0 => Nat.add_le_add_right (Nat.mul_le_mul_left a (Nat.zero_le _)) c
  | n + 1 => Nat.add_le_add_right (Nat.mul_le_mul_left a (pow_up (n + 1) (k + 3) (Nat.succ_le_succ (Nat.zero_le n)) 1)) c

theorem g_time (k : Nat) (z w : List Bool) : gB k z w <= pw (aG k) (cG k) (k + 4) z.length := by
  have hX : 2 * z.length + 2 <= (2 * z.length + 2) ^ (k + 3) := pow_ge (2 * z.length + 1) (k + 2)
  have h1 : 1 <= (2 * z.length + 2) ^ (k + 3) :=
    Nat.le_trans (Nat.le_trans (Found.Pnp2367.ble_le 1 2 rfl) (Nat.le_add_left 2 (2 * z.length))) hX
  have hE : eB k z [] <= (58 + (k + 1) * 23) * (2 * z.length + 2) ^ (k + 3) := by
    show (match Found.Pnp2394.takeR z with
      | none => 12 * (enc z []).length + 13 * z.length + 11 + (3 * z.length + 1) + (10 * z.length + 4) + 1
      | some c => 12 * (enc z []).length + 13 * z.length + 11 + (3 * z.length + 1) + (10 * z.length + 4) +
          (4 * c.length + 2) + powB (k + 1) 1 (2 * c.length + 1) + (3 * (1 * (2 * c.length + 1) ^ (k + 1)) + 1) +
          (3 * (2 * c.length + 1) + 1) + 2 + (7 * z.length + 5 * Rof k c + 3) + 1) <= _
    rw [Found.Pnp2417.len_enc]
    cases ht : Found.Pnp2394.takeR z with
    | none => exact e_none z.length _ _ hX
    | some c =>
      have hc := Found.Pnp2400.takeR_len z c ht
      have hY : (2 * c.length + 1) ^ (k + 1) <= (2 * z.length + 2) ^ (k + 3) :=
        Nat.le_trans (pow_mono_base _ _ (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hc) 1)
          (Nat.le_succ _)) (k + 1)) (pow_up (2 * z.length + 2) (k + 1) (Nat.le_trans (Found.Pnp2367.ble_le 1 2 rfl)
          (Nat.le_add_left 2 (2 * z.length))) 2)
      exact e_lin z.length c.length _ _ _ _ hc hX hY (p_bound k c.length z.length hc)
  have hB : (match endB k z with
      | true => (match Found.Pnp2394.takeR z with
        | some c => gEnd k z c
        | none => 0)
      | false => 1 + 1 + uBd k z w) <= BK k * (2 * z.length + 2) ^ (k + 3) := by
    have hU : uBd k z w <= (16 * k + 3790) * (2 * z.length + 2) ^ (k + 3) := by
      have a : uBd k z w <= (16 * k + 3790) * (z.length + 1) ^ (k + 3) := by
        cases hb : Nat.ble w.length (1 * z.length ^ (k + 1)) with
        | true => exact Found.Pnp2417.uBd_le k z w hb
        | false =>
          show Found.Pnp2402.fB k z.length + (match Nat.ble w.length (1 * z.length ^ (k + 1)) with
            | true => Found.Pnp2401.bB z w
            | false => 0) <= _
          rw [hb]
          exact Found.Pnp2403.time_false k z.length
      exact Nat.le_trans a (Nat.mul_le_mul_left _ (pow_mono_base _ _
        (Nat.le.intro (show z.length + 1 + (z.length + 1) = 2 * z.length + 2 by lib_nat)) (k + 3)))
    cases he : endB k z with
    | false => exact non_lin z.length _ _ (CS k) _ hX hU
    | true =>
      cases ht : Found.Pnp2394.takeR z with
      | none => exact Nat.zero_le _
      | some c =>
        have h2 : 2 ^ (Rof k c) <= z.length := by
          have hb : endB k z = Nat.ble 1 (Found.Pnp2408.halfIt (Rof k c) z.length) := by
            show (match Found.Pnp2394.takeR z with
              | none => false
              | some c => Nat.ble 1 (Found.Pnp2408.halfIt (Rof k c) z.length)) = _
            rw [ht]
          rw [he] at hb
          exact (Found.Pnp2408.pow_half (Rof k c) z.length).2 (Found.Pnp2367.ble_le _ _ hb.symm)
        have hS : Found.Pnp2417.scB k z [] c <= CS k * (2 * z.length + 2) ^ (k + 3) :=
          Nat.le_trans (sc_poly k z c h2) (Nat.mul_le_mul_left _ (pow_mono_base _ _
            (Nat.le.intro (show z.length + (z.length + 2) = 2 * z.length + 2 by lib_nat)) (k + 3)))
        exact end_lin z.length _ _ (CS k) (16 * k + 3790) hX hS
  have T := tot _ _ _ _ _ _ h1 (gp_lin z _ hX) hE hB
  exact Nat.le_trans T (Nat.le_trans (q_pw (GK k) k z.length) (pw_up _ _ k z.length))

end Found.Pnp2425

#print axioms Found.Pnp2425.pow_up
#print axioms Found.Pnp2425.e_lin
#print axioms Found.Pnp2425.e_none
#print axioms Found.Pnp2425.mA
#print axioms Found.Pnp2425.p_bound
#print axioms Found.Pnp2425.end_lin
#print axioms Found.Pnp2425.non_lin
#print axioms Found.Pnp2425.gp_lin
#print axioms Found.Pnp2425.tot
#print axioms Found.Pnp2425.q_pw
#print axioms Found.Pnp2425.pw_up
#print axioms Found.Pnp2425.g_time
