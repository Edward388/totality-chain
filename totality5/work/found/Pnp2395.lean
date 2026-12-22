/-
  T330 piece 2395. found/Pnp2395 -- a polynomial bound on the replay core (cell 3, step (S0')).

  coreB p t X (Pnp2370) is the step bound of the replay core. Written in the four lengths E = |encP p|, T = |t|,
  R = |rcode t| and X = |input|, it is a polynomial of degree 3. core_le: coreB p t X <= 24 (E + 1)^2 U + 68 (E + 1) U + 204 U with U = T + R + X + 1.
  The proof is two identities in four atoms (core_poly): the left side in normal form, and the right side equal
  to it plus a polynomial with nonnegative coefficients.
    * t_out, t_it, t_itm, t_sumA, t_sum, t_rhs1, t_rhs2, t_rhsA, t_rhs, core_poly, core_le.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2394
import lib.Semi

namespace Found.Pnp2395

set_option autoImplicit false

open Found.Pnp20 (Ins)
open Found.Pnp2338 (rcode)

theorem t_out (E T R X : Nat) : 10 * R + 10 * X + 8 * 16 + 30 + 1 + (T * ((16 * E + 8 * 16 + 50) + 3) + 1) + (16 * E + 21) + 1 + 6 * (X + T) + 40 = 10 * R + 16 * X + 222 + 16 * (E * T) + 187 * T + 16 * E := by lib_nat

theorem t_it (E T R X : Nat) : (10 * R + 10 * X + 8 * (0 + (E + 1)) + 30 + 1 + (T * ((16 * E + 8 * (0 + (E + 1)) + 50) + 3) + 1) + (16 * E + 21) + 1) + X + T + 4 = 10 * R + 11 * X + 24 * E * T + 62 * T + 24 * E + 66 := by lib_nat

theorem t_itm (E T R X : Nat) : (E + 1) * (10 * R + 11 * X + 24 * E * T + 62 * T + 24 * E + 66) = 10 * (E * R) + 11 * (E * X) + 24 * (E * E) + 90 * E + 24 * (E * E * T) + 86 * (E * T) + 10 * R + 11 * X + 66 + 62 * T := by lib_nat

theorem t_sumA (m_er m_ex m_ee m_e m_eet m_et m_r m_x m_t : Nat) :
    (10 * m_r + 16 * m_x + 222 + 16 * m_et + 187 * m_t + 16 * m_e) + (10 * m_e + 4) + ((10 * m_er + 11 * m_ex + 24 * m_ee + 90 * m_e + 24 * m_eet + 86 * m_et + 10 * m_r + 11 * m_x + 66 + 62 * m_t) + 1) + (6 * (m_x + m_t) + 2) + 1 = 20 * m_r + 33 * m_x + 296 + 102 * m_et + 255 * m_t + 116 * m_e + 10 * m_er + 11 * m_ex + 24 * m_ee + 24 * m_eet := by lib_nat

theorem t_sum (E T R X : Nat) :
    (10 * R + 16 * X + 222 + 16 * (E * T) + 187 * T + 16 * E) + (10 * E + 4) + ((10 * (E * R) + 11 * (E * X) + 24 * (E * E) + 90 * E + 24 * (E * E * T) + 86 * (E * T) + 10 * R + 11 * X + 66 + 62 * T) + 1) + (6 * (X + T) + 2) + 1 = 20 * R + 33 * X + 296 + 102 * (E * T) + 255 * T + 116 * E + 10 * (E * R) + 11 * (E * X) + 24 * (E * E) + 24 * (E * E * T) :=
  t_sumA (E * R) (E * X) (E * E) E (E * E * T) (E * T) R X T

theorem t_rhs1 (E U : Nat) :
    24 * (E + 1) * (E + 1) * U + 68 * (E + 1) * U + 204 * U = 24 * (E * E * U) + 116 * (E * U) + 296 * U := by lib_nat

theorem t_rhs2 (f e T R X : Nat) :
    24 * (f * (T + R + X + 1)) + 116 * (e * (T + R + X + 1)) + 296 * (T + R + X + 1) =
      24 * (f * T) + 24 * (f * R) + 24 * (f * X) + 24 * f + 116 * (e * T) + 116 * (e * R) + 116 * (e * X) + 116 * e +
      296 * T + 296 * R + 296 * X + 296 := by lib_nat

theorem t_rhsA (m_er m_ex m_ee m_e m_eet m_et m_r m_x m_t m_eer m_eex : Nat) : 24 * m_eet + 24 * m_eer + 24 * m_eex + 24 * m_ee + 116 * m_et + 116 * m_er + 116 * m_ex + 116 * m_e + 296 * m_t + 296 * m_r + 296 * m_x + 296 = (20 * m_r + 33 * m_x + 296 + 102 * m_et + 255 * m_t + 116 * m_e + 10 * m_er + 11 * m_ex + 24 * m_ee + 24 * m_eet) + (24 * m_eer + 24 * m_eex + 14 * m_et + 106 * m_er + 105 * m_ex + 41 * m_t + 276 * m_r + 263 * m_x) := by lib_nat

theorem t_rhs (E T R X : Nat) : 24 * (E + 1) * (E + 1) * (T + R + X + 1) + 68 * (E + 1) * (T + R + X + 1) + 204 * (T + R + X + 1) = (20 * R + 33 * X + 296 + 102 * (E * T) + 255 * T + 116 * E + 10 * (E * R) + 11 * (E * X) + 24 * (E * E) + 24 * (E * E * T)) + (24 * (E * E * R) + 24 * (E * E * X) + 14 * (E * T) + 106 * (E * R) + 105 * (E * X) + 41 * T + 276 * R + 263 * X) :=
  ((t_rhs1 E (T + R + X + 1)).trans (t_rhs2 (E * E) E T R X)).trans (t_rhsA (E * R) (E * X) (E * E) E (E * E * T) (E * T) R X T (E * E * R) (E * E * X))

theorem core_poly (E T R X : Nat) :
    (10 * R + 10 * X + 8 * 16 + 30 + 1 + (T * ((16 * E + 8 * 16 + 50) + 3) + 1) + (16 * E + 21) + 1 + 6 * (X + T) + 40) + (10 * E + 4) + ((E + 1) * ((10 * R + 10 * X + 8 * (0 + (E + 1)) + 30 + 1 + (T * ((16 * E + 8 * (0 + (E + 1)) + 50) + 3) + 1) + (16 * E + 21) + 1) + X + T + 4) + 1) + (6 * (X + T) + 2) + 1 <= 24 * (E + 1) * (E + 1) * (T + R + X + 1) + 68 * (E + 1) * (T + R + X + 1) + 204 * (T + R + X + 1) := by
  rw [t_out, t_it, t_itm, t_sum, t_rhs]
  exact Nat.le_add_right _ _

theorem core_le (p : List Ins) (t : List (Option Bool)) (X : Nat) :
    Found.Pnp2370.coreB p t X <=
      24 * ((Found.Pnp238.encP p).length + 1) * ((Found.Pnp238.encP p).length + 1) *
        (t.length + (rcode t).length + X + 1) +
      68 * ((Found.Pnp238.encP p).length + 1) * (t.length + (rcode t).length + X + 1) +
      204 * (t.length + (rcode t).length + X + 1) :=
  core_poly (Found.Pnp238.encP p).length t.length (rcode t).length X

end Found.Pnp2395

#print axioms Found.Pnp2395.t_out
#print axioms Found.Pnp2395.t_it
#print axioms Found.Pnp2395.t_itm
#print axioms Found.Pnp2395.t_sumA
#print axioms Found.Pnp2395.t_sum
#print axioms Found.Pnp2395.t_rhs1
#print axioms Found.Pnp2395.t_rhs2
#print axioms Found.Pnp2395.t_rhsA
#print axioms Found.Pnp2395.t_rhs
#print axioms Found.Pnp2395.core_poly
#print axioms Found.Pnp2395.core_le
