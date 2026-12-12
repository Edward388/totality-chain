/-
  T330 piece 207. found/Pnp207 -- Tseitin formulas of hypercubes need exponentially many
  clauses in resolution.

    * q_exp: if 3k <= 2^d then Q_d expands: ExpIn (Q d) (2^d) k (from the isoperimetric
      inequality Pnp204.iso);
    * p2_3: 2^{e+3} = 8 * 2^e;
    * q_size: if 8(e+3) j + 1 <= 2^e and j >= 1, every resolution refutation of the Tseitin
      formula of Q_{e+3} (2^{e+3} vertices, degree e+3, so at most 2^{e+3} 2^{e+3} distinct
      clauses) has at least 2^j distinct clauses (threshold D = 2^e, k = 2^{e+1},
      b = 8(e+3) j, c = (8e+23) 2^e).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp206

namespace Found.Pnp207

open Found.Pnp62 (RProof)
open Found.Pnp100 (dd)
open Found.Pnp93 (nodes)
open Found.Pnp191 (asg)
open Found.Pnp194 (sz)
open Found.Pnp196 (cnt bnd)
open Found.Pnp197 (ts)
open Found.Pnp199 (ExpIn ts_size_in)
open Found.Pnp202 (pw_pos cancel_l)
open Found.Pnp204 (p2 Q iso in_outF)
open Found.Pnp205 (p2_pos len_Q q_noloop deg_q bnd_crL)
open Found.Pnp206 (q_conn)

theorem q_exp (d k : Nat) (hk : 3 * k <= p2 d) : ExpIn (Q d) (p2 d) k := fun s hj h1 h2 => by
  rw [bnd_crL]
  have ha : cnt (asg s) (p2 d) = sz s := Found.Pnp201.sz_eq s (p2 d) hj
  have hab := in_outF (asg s) (p2 d)
  rw [ha] at hab
  have hb : p2 d <= 3 * cnt (fun i => !(asg s i)) (p2 d) := by
    cases Nat.lt_or_ge (3 * cnt (fun i => !(asg s i)) (p2 d)) (p2 d) with
    | inr t => exact t
    | inl t =>
      have e : 3 * sz s + 3 * cnt (fun i => !(asg s i)) (p2 d) = 2 * p2 d + p2 d := by
        rw [← Nat.mul_add, hab, Found.Pnp201.three_mul]
      have q : 3 * sz s + 3 * cnt (fun i => !(asg s i)) (p2 d) < 2 * p2 d + p2 d :=
        Nat.lt_of_le_of_lt (Nat.add_le_add_right h2 _) (Nat.add_lt_add_left t _)
      rw [e] at q
      exact absurd q (Nat.lt_irrefl _)
  have three : 1 <= 3 := Nat.le_of_ble_eq_true rfl
  refine iso d (asg s) k ?_ ?_
  · rw [ha]
    exact cancel_l 3 _ _ three (Nat.le_trans hk h1)
  · exact cancel_l 3 _ _ three (Nat.le_trans hk hb)

theorem p2_3 (e : Nat) : p2 (e + 3) = 8 * p2 e := by
  show (p2 e + p2 e + (p2 e + p2 e)) + (p2 e + p2 e + (p2 e + p2 e)) = 8 * p2 e
  rw [← Nat.two_mul, ← Nat.two_mul, ← Nat.two_mul, ← Found.Pnp99.mul_assoc', ← Found.Pnp99.mul_assoc']

theorem a_eq (e : Nat) : 8 * e + 23 + 1 = 8 * (e + 3) := by
  rw [Nat.mul_add]

/-- Tseitin formulas of hypercubes need 2^j distinct clauses in resolution. -/
theorem q_size (chi : Nat -> Bool) (e j : Nat) (hj : 1 <= j) (hej : 8 * (e + 3) * j + 1 <= p2 e)
    (p : RProof (ts (Q (e + 3)) chi (p2 (e + 3))) []) : 2 ^ j <= (dd (nodes p)).length := by
  let P := p2 e
  let A := 8 * e + 23
  have hP : 1 <= P := p2_pos e
  have hA1 : A + 1 = 8 * (e + 3) := a_eq e
  -- 2|E| = (A+1) P
  have hE : (Q (e + 3)).length + (Q (e + 3)).length = (A + 1) * P := by
    rw [len_Q, p2_3, hA1, ← Found.Pnp99.mul_assoc', Nat.mul_comm (e + 3) 8]
  have hdc : P + A * P = (Q (e + 3)).length + (Q (e + 3)).length := by
    rw [hE]
    exact (Nat.add_comm P (A * P)).trans (Nat.succ_mul A P).symm
  have hdeg : forall u, u < p2 (e + 3) -> Found.Pnp198.degL u (Q (e + 3)) <= P := fun u _ => by
    refine Nat.le_trans (deg_q (e + 3) u) ?_
    have t1 : 2 * (e + 3) <= 8 * (e + 3) := Nat.mul_le_mul_right _ (Nat.le_of_ble_eq_true rfl)
    have t2 : 8 * (e + 3) <= 8 * (e + 3) * j := by
      have q := Nat.mul_le_mul_left (8 * (e + 3)) hj
      rw [Nat.mul_one] at q
      exact q
    exact Nat.le_trans t1 (Nat.le_trans t2 (Nat.le_trans (Nat.le_succ _) hej))
  have hm : 2 <= p2 (e + 3) := by
    rw [p2_3]
    exact Nat.le_trans (Nat.le_of_ble_eq_true rfl : 2 <= 8 * 1) (Nat.mul_le_mul_left 8 hP)
  have hk3 : 3 * (2 * P) <= p2 (e + 3) := by
    rw [p2_3, ← Found.Pnp99.mul_assoc']
    exact Nat.mul_le_mul_right P (Nat.le_of_ble_eq_true rfl)
  have hk : P + (A + 1) * j + 1 <= 2 * P := by
    rw [Nat.two_mul, Nat.add_assoc, hA1]
    exact Nat.add_le_add_left hej P
  have t := ts_size_in (Q (e + 3)) chi (p2 (e + 3)) P (A * P) ((A + 1) * j) (2 * P) hdc hdeg
    (q_noloop (e + 3)) (fun t ht => q_conn (e + 3) t ht) hm (q_exp (e + 3) (2 * P) hk3) hk p
  rw [hE, Found.Owf12.mul_pow' (A + 1) P, Found.Owf12.mul_pow' A P] at t
  have mp : A ^ ((A + 1) * j) * 2 ^ j <= (A + 1) ^ ((A + 1) * j) := Found.Owf12.miss_pow A j
  have u := Nat.mul_le_mul_right (P ^ ((A + 1) * j)) mp
  have P1 : 1 <= A ^ ((A + 1) * j) * P ^ ((A + 1) * j) :=
    Nat.mul_le_mul (pw_pos A (Nat.le_add_left 1 (8 * e + 22)) _) (pw_pos P hP _)
  apply cancel_l _ _ _ P1
  have l : A ^ ((A + 1) * j) * P ^ ((A + 1) * j) * 2 ^ j =
      A ^ ((A + 1) * j) * 2 ^ j * P ^ ((A + 1) * j) := by
    rw [Found.Pnp99.mul_assoc', Found.Pnp99.mul_assoc', Nat.mul_comm (P ^ ((A + 1) * j))]
  rw [l, Nat.mul_comm (A ^ ((A + 1) * j) * P ^ ((A + 1) * j))]
  exact Nat.le_trans u t

end Found.Pnp207

#print axioms Found.Pnp207.q_exp
#print axioms Found.Pnp207.p2_3
#print axioms Found.Pnp207.a_eq
#print axioms Found.Pnp207.q_size
