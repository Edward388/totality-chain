/-
  T330 piece 1160. found/Pnp1160 -- the step bound of the universal check is linear (route (a)-2,
  PNP_MAP note 91 (c): univP of Pnp1159 written as a linear form, one stage at a time (frBP, fB1P,
  fBP, fullP, univP); with the format cost cF w cf, the start length bound M, the bound Lj on
  register 35 and the bound Sx of the register stage as variables, every coefficient depends on the
  program and on w, K, cb alone:
  univP = (1170 + 9 K + K cb + 210 cP w + 60 cOk P w + 15 qK P w) T' + 179 M + 60 Lj + 3 K Sx
          + 180 cF w cf + (1990 + 180 cP w + 60 cOk P w + 15 qK P w + 195 w + 53 K + K cb)).

  a1-a5 (a5 through a5a with the repeated sum an atom, and a5b through a5g with every numeral an atom): the identities with every quantity an atom (lib_nat). frBP_eq, fB1P_eq, fBP_eq, fullP_eq,
  univP_eq: the stage bounds as linear forms.
    * a1, a2, a3, a4g, a4, a5a, a5g, a5b, a5, frBP_eq, fB1P_eq, fBP_eq, fullP_eq, univP_eq.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1159
import lib.Semi

namespace Found.Pnp1160

set_option autoImplicit false

open Found.Pnp774 (IIns)
open Found.Pnp1143 (cP)
open Found.Pnp1148 (cOk)
open Found.Pnp1072 (qK)
open Found.Pnp1037 (cF)
open Found.Pnp1155 (frBP)
open Found.Pnp1156 (fB1P fBP)
open Found.Pnp1158 (fullP)
open Found.Pnp1159 (univP)
open Found.Pnp1153 (lpP)
open Found.Pnp1152 (aBP)
open Found.Pnp1095 (rgB)
open Found.Pnp1034 (cR)

set_option maxHeartbeats 0 in
theorem a1 (T L F p : Nat) :
    T * (p + 2) + F + 1 + 1 + (L + (T * (p + 2) + F + 1 + 1) + 1 + (L + (T * (p + 2) + F + 1 + 1) + 1) + (7 * T + 2)) =
    13 * T + 3 * T * p + 2 * L + 3 * F + 10 := by
  lib_nat

set_option maxHeartbeats 0 in
theorem a2 (T L Lj F p o : Nat) :
    (13 * T + 3 * T * p + 2 * L + 3 * F + 10) + (T * (o + 2) + 1 + Lj) =
    15 * T + 3 * T * p + T * o + 2 * L + Lj + 3 * F + 11 := by
  lib_nat

set_option maxHeartbeats 0 in
theorem a3 (Tq L Lj F p o w : Nat) :
    (15 * (Tq + 1) + 3 * (Tq + 1) * p + (Tq + 1) * o + 2 * L + Lj + 3 * F + 11) + ((L + (15 * (Tq + 1) + 3 * (Tq + 1) * p + (Tq + 1) * o + 2 * L + Lj + 3 * F + 11)) + 1 + ((L + (15 * (Tq + 1) + 3 * (Tq + 1) * p + (Tq + 1) * o + 2 * L + Lj + 3 * F + 11)) + 1) + ((L + (15 * (Tq + 1) + 3 * (Tq + 1) * p + (Tq + 1) * o + 2 * L + Lj + 3 * F + 11)) + 1) + (7 * (Tq + 1) + 2) + 1 + (Tq * (p + 2) + 1) + (w * 12 + 1 + (Tq * (p + 2) + 1) + w)) =
    12 * p + 4 * o + 13 * w + 71 * Tq + 14 * Tq * p + 4 * Tq * o + 11 * L + 4 * Lj + 12 * F + 120 := by
  lib_nat

theorem a4g (a1 a2 a4 a5 a6 a9 a10 a11 n s7 n2 : Nat) (Tq L Lj F p o w q : Nat) :
    (a1 * p + a2 * o + a4 * w + a5 * Tq + a6 * Tq * p + a2 * Tq * o + a9 * L + a10 * Lj + a11 * F + n) + (s7 * (Tq + 1) + n2) + (1 + (q * (Tq + 1) + 1)) =
    a1 * p + a2 * o + q + a4 * w + (a5 + s7) * Tq + a6 * Tq * p + a2 * Tq * o + Tq * q + a9 * L + a10 * Lj + a11 * F + (n + s7 + n2 + 1 + 1) := by
  lib_nat

theorem a4 (Tq L Lj F p o w q : Nat) :
    (12 * p + 4 * o + 13 * w + 71 * Tq + 14 * Tq * p + 4 * Tq * o + 11 * L + 4 * Lj + 12 * F + 120) + (7 * (Tq + 1) + 2) + (1 + (q * (Tq + 1) + 1)) =
    12 * p + 4 * o + q + 13 * w + 78 * Tq + 14 * Tq * p + 4 * Tq * o + Tq * q + 11 * L + 4 * Lj + 12 * F + 131 :=
  a4g 12 4 13 71 14 11 4 12 120 7 2 Tq L Lj F p o w q

set_option maxHeartbeats 0 in
theorem a5a (X M K Sx Tq cb : Nat) :
    X + (((M + X) + 1) + ((M + X) + 1) + (7 * K + 2) + (4 * (M + X + (((M + X) + 1) + ((M + X) + 1) + (7 * K + 2)) + 1) + (K * ((Sx + 1) + (Sx + 1) + (Sx + 1) + (7 * (Tq + 1) + 2) + ((Tq + 1) * (cb + 2) + 1) + 1 + 2) + 1))) =
    15 * X + 14 * M + 53 * K + K * cb + 9 * K * Tq + K * Tq * cb + 3 * K * Sx + 25 := by
  lib_nat

theorem a5g (c a1 a2 a4 a5 a6 a9 a10 a11 n m14 m53 n9 n3 e : Nat) (Tq M Lj F p o w q K cb Sx : Nat) :
    c * (a1 * p + a2 * o + q + a4 * w + a5 * Tq + a6 * Tq * p + a2 * Tq * o + Tq * q + a9 * M + a10 * Lj + a11 * F + n) +
      m14 * M + m53 * K + K * cb + n9 * K * Tq + K * Tq * cb + n3 * K * Sx + e =
    (c * a1) * p + (c * a2) * o + c * q + (c * a4) * w + m53 * K + K * cb + n9 * K * Tq + K * Tq * cb + n3 * K * Sx +
      (c * a5) * Tq + (c * a6) * Tq * p + (c * a2) * Tq * o + c * Tq * q + (c * a9 + m14) * M + (c * a10) * Lj +
      (c * a11) * F + (c * n + e) := by
  lib_nat

theorem a5b (Tq M Lj F p o w q K cb Sx : Nat) :
    15 * (12 * p + 4 * o + q + 13 * w + 78 * Tq + 14 * Tq * p + 4 * Tq * o + Tq * q + 11 * M + 4 * Lj + 12 * F + 131) + 14 * M + 53 * K + K * cb + 9 * K * Tq + K * Tq * cb + 3 * K * Sx + 25 =
    180 * p + 60 * o + 15 * q + 195 * w + 53 * K + K * cb + 9 * K * Tq + K * Tq * cb + 3 * K * Sx + 1170 * Tq + 210 * Tq * p + 60 * Tq * o + 15 * Tq * q + 179 * M + 60 * Lj + 180 * F + 1990 :=
  a5g 15 12 4 13 78 14 11 4 12 131 14 53 9 3 25 Tq M Lj F p o w q K cb Sx

theorem a5 (Tq M Lj F p o w q K cb Sx : Nat) :
    (12 * p + 4 * o + q + 13 * w + 78 * Tq + 14 * Tq * p + 4 * Tq * o + Tq * q + 11 * M + 4 * Lj + 12 * F + 131) + (((M + (12 * p + 4 * o + q + 13 * w + 78 * Tq + 14 * Tq * p + 4 * Tq * o + Tq * q + 11 * M + 4 * Lj + 12 * F + 131)) + 1) + ((M + (12 * p + 4 * o + q + 13 * w + 78 * Tq + 14 * Tq * p + 4 * Tq * o + Tq * q + 11 * M + 4 * Lj + 12 * F + 131)) + 1) + (7 * K + 2) + (4 * (M + (12 * p + 4 * o + q + 13 * w + 78 * Tq + 14 * Tq * p + 4 * Tq * o + Tq * q + 11 * M + 4 * Lj + 12 * F + 131) + (((M + (12 * p + 4 * o + q + 13 * w + 78 * Tq + 14 * Tq * p + 4 * Tq * o + Tq * q + 11 * M + 4 * Lj + 12 * F + 131)) + 1) + ((M + (12 * p + 4 * o + q + 13 * w + 78 * Tq + 14 * Tq * p + 4 * Tq * o + Tq * q + 11 * M + 4 * Lj + 12 * F + 131)) + 1) + (7 * K + 2)) + 1) + (K * ((Sx + 1) + (Sx + 1) + (Sx + 1) + (7 * (Tq + 1) + 2) + ((Tq + 1) * (cb + 2) + 1) + 1 + 2) + 1))) =
    180 * p + 60 * o + 15 * q + 195 * w + 53 * K + K * cb + 9 * K * Tq + K * Tq * cb + 3 * K * Sx + 1170 * Tq + 210 * Tq * p + 60 * Tq * o + 15 * Tq * q + 179 * M + 60 * Lj + 180 * F + 1990 :=
  (a5a _ M K Sx Tq cb).trans (a5b Tq M Lj F p o w q K cb Sx)

theorem frBP_eq (w cf T L : Nat) : frBP T w cf L =
    13 * T + 3 * T * (cP w) + 2 * L + 3 * (cF w cf) + 10 :=
  a1 T L (cF w cf) (cP w)

theorem fB1P_eq (P : List IIns) (T w cf L Lj : Nat) : fB1P P T w cf L Lj =
    15 * T + 3 * T * (cP w) + T * (cOk P w) + 2 * L + Lj + 3 * (cF w cf) + 11 := by
  show frBP T w cf L + (T * (cOk P w + 2) + 1 + Lj) = _
  rw [frBP_eq]
  exact a2 T L Lj (cF w cf) (cP w) (cOk P w)

theorem fBP_eq (P : List IIns) (T' w cf L Lj : Nat) : fBP P T' w cf L Lj =
    12 * (cP w) + 4 * (cOk P w) + 13 * w + 71 * T' + 14 * T' * (cP w) + 4 * T' * (cOk P w) + 11 * L + 4 * Lj + 12 * (cF w cf) + 120 := by
  show fB1P P (T' + 1) w cf L Lj + (lpP (L + fB1P P (T' + 1) w cf L Lj) T' w + aBP w (T' * (cP w + 2) + 1)) = _
  rw [fB1P_eq]
  exact a3 T' L Lj (cF w cf) (cP w) (cOk P w) w

theorem fullP_eq (P : List IIns) (T' w cf L Lj : Nat) : fullP P T' w cf L Lj =
    12 * (cP w) + 4 * (cOk P w) + (qK P w) + 13 * w + 78 * T' + 14 * T' * (cP w) + 4 * T' * (cOk P w) + T' * (qK P w) + 11 * L + 4 * Lj + 12 * (cF w cf) + 131 := by
  show fBP P T' w cf L Lj + (7 * (T' + 1) + 2) + (1 + (qK P w * (T' + 1) + 1)) = _
  rw [fBP_eq]
  exact a4 T' L Lj (cF w cf) (cP w) (cOk P w) w (qK P w)

theorem univP_eq (P : List IIns) (T' w cf Lj M K cb Sx : Nat) : univP P T' w cf Lj M K cb Sx =
    180 * (cP w) + 60 * (cOk P w) + 15 * (qK P w) + 195 * w + 53 * K + K * cb + 9 * K * T' + K * T' * cb + 3 * K * Sx + 1170 * T' + 210 * T' * (cP w) + 60 * T' * (cOk P w) + 15 * T' * (qK P w) + 179 * M + 60 * Lj + 180 * (cF w cf) + 1990 := by
  show fullP P T' w cf M Lj + (rgB M (fullP P T' w cf M Lj) K + (4 * (M + fullP P T' w cf M Lj + rgB M (fullP P T' w cf M Lj) K + 1) +
    (K * (cR (T' + 1) cb Sx + 2) + 1))) = _
  rw [fullP_eq]
  exact a5 T' M Lj (cF w cf) (cP w) (cOk P w) w (qK P w) K cb Sx

end Found.Pnp1160

#print axioms Found.Pnp1160.a1
#print axioms Found.Pnp1160.a2
#print axioms Found.Pnp1160.a3
#print axioms Found.Pnp1160.a4g
#print axioms Found.Pnp1160.a4
#print axioms Found.Pnp1160.a5a
#print axioms Found.Pnp1160.a5g
#print axioms Found.Pnp1160.a5b
#print axioms Found.Pnp1160.a5
#print axioms Found.Pnp1160.frBP_eq
#print axioms Found.Pnp1160.fB1P_eq
#print axioms Found.Pnp1160.fBP_eq
#print axioms Found.Pnp1160.fullP_eq
#print axioms Found.Pnp1160.univP_eq
