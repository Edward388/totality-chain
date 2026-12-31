/-
  lang/SCBExtKunProj1 — SC_MAP step S4e on the exterior model (g = 1): the Künneth decomposition of the diagonal.
  With the digits 0, 1, 2, 3 of degrees 0, 1, 1, 2 and π_k the degree-k projector (pk k a c = δ_(a c) δ_(k, deg a)):
      corr[Δ]_(a c) = π_0 + π_1 + π_2                                                             (kun_sum_ac)
      Σ_b π_k(a, b) π_k(b, c) = π_k(a, c)                                                          (idem_k_ac)
      str π_0 = 1, str π_1 = −2, str π_2 = 1   (str π_k = (−1)^k b_k)                               (str_proj_k)
  so the diagonal splits into idempotent Künneth components whose supertraces are the signed Betti numbers
  (lang/SCBExtDiag1, lang/SCBExtLefTr1; exterior model only, S4 stays open).
    dlt, dg, pk, kun_sum_00, …, kun_sum_33, idem_0_00, …, idem_2_33, str_proj_0, str_proj_1, str_proj_2
  Lean 4 core plus lang/SCBExtDiag1; proofs by hand (lib_ring), no axioms.
-/
import lang.SCBExtDiag1

namespace SCBExtKunProj1

open DetChain LibRing SCBExtMul SCBFourExp1

section
variable {R : Type} (K : CRing R)

/-- the Kronecker delta on natural numbers, by structural recursion. -/
def dlt : Nat → Nat → R
  | 0, 0 => K.one
  | 0, _ + 1 => K.zero
  | _ + 1, 0 => K.zero
  | a + 1, c + 1 => dlt a c

/-- the degree of a digit of the g = 1 exterior model. -/
def dg : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 2
  | _ + 4 => 0

/-- the degree-k Künneth projector. -/
def pk (k a c : Nat) : R := K.mul (dlt K a c) (dlt K k (dg a))

theorem kun_sum_00 : corr K (SCBExtDiag1.dT K) 0 0 = K.add (K.add (pk K 0 0 0) (pk K 1 0 0)) (pk K 2 0 0) := by
  rw [SCBExtDiag1.diag_00 K]
  show K.one = K.add (K.add (K.mul K.one K.one) (K.mul K.one K.zero)) (K.mul K.one K.zero)
  lib_ring

theorem kun_sum_01 : corr K (SCBExtDiag1.dT K) 0 1 = K.add (K.add (pk K 0 0 1) (pk K 1 0 1)) (pk K 2 0 1) := by
  rw [SCBExtDiag1.diag_01 K]
  show K.zero = K.add (K.add (K.mul K.zero K.one) (K.mul K.zero K.zero)) (K.mul K.zero K.zero)
  lib_ring

theorem kun_sum_02 : corr K (SCBExtDiag1.dT K) 0 2 = K.add (K.add (pk K 0 0 2) (pk K 1 0 2)) (pk K 2 0 2) := by
  rw [SCBExtDiag1.diag_02 K]
  show K.zero = K.add (K.add (K.mul K.zero K.one) (K.mul K.zero K.zero)) (K.mul K.zero K.zero)
  lib_ring

theorem kun_sum_03 : corr K (SCBExtDiag1.dT K) 0 3 = K.add (K.add (pk K 0 0 3) (pk K 1 0 3)) (pk K 2 0 3) := by
  rw [SCBExtDiag1.diag_03 K]
  show K.zero = K.add (K.add (K.mul K.zero K.one) (K.mul K.zero K.zero)) (K.mul K.zero K.zero)
  lib_ring

theorem kun_sum_10 : corr K (SCBExtDiag1.dT K) 1 0 = K.add (K.add (pk K 0 1 0) (pk K 1 1 0)) (pk K 2 1 0) := by
  rw [SCBExtDiag1.diag_10 K]
  show K.zero = K.add (K.add (K.mul K.zero K.zero) (K.mul K.zero K.one)) (K.mul K.zero K.zero)
  lib_ring

theorem kun_sum_11 : corr K (SCBExtDiag1.dT K) 1 1 = K.add (K.add (pk K 0 1 1) (pk K 1 1 1)) (pk K 2 1 1) := by
  rw [SCBExtDiag1.diag_11 K]
  show K.one = K.add (K.add (K.mul K.one K.zero) (K.mul K.one K.one)) (K.mul K.one K.zero)
  lib_ring

theorem kun_sum_12 : corr K (SCBExtDiag1.dT K) 1 2 = K.add (K.add (pk K 0 1 2) (pk K 1 1 2)) (pk K 2 1 2) := by
  rw [SCBExtDiag1.diag_12 K]
  show K.zero = K.add (K.add (K.mul K.zero K.zero) (K.mul K.zero K.one)) (K.mul K.zero K.zero)
  lib_ring

theorem kun_sum_13 : corr K (SCBExtDiag1.dT K) 1 3 = K.add (K.add (pk K 0 1 3) (pk K 1 1 3)) (pk K 2 1 3) := by
  rw [SCBExtDiag1.diag_13 K]
  show K.zero = K.add (K.add (K.mul K.zero K.zero) (K.mul K.zero K.one)) (K.mul K.zero K.zero)
  lib_ring

theorem kun_sum_20 : corr K (SCBExtDiag1.dT K) 2 0 = K.add (K.add (pk K 0 2 0) (pk K 1 2 0)) (pk K 2 2 0) := by
  rw [SCBExtDiag1.diag_20 K]
  show K.zero = K.add (K.add (K.mul K.zero K.zero) (K.mul K.zero K.one)) (K.mul K.zero K.zero)
  lib_ring

theorem kun_sum_21 : corr K (SCBExtDiag1.dT K) 2 1 = K.add (K.add (pk K 0 2 1) (pk K 1 2 1)) (pk K 2 2 1) := by
  rw [SCBExtDiag1.diag_21 K]
  show K.zero = K.add (K.add (K.mul K.zero K.zero) (K.mul K.zero K.one)) (K.mul K.zero K.zero)
  lib_ring

theorem kun_sum_22 : corr K (SCBExtDiag1.dT K) 2 2 = K.add (K.add (pk K 0 2 2) (pk K 1 2 2)) (pk K 2 2 2) := by
  rw [SCBExtDiag1.diag_22 K]
  show K.one = K.add (K.add (K.mul K.one K.zero) (K.mul K.one K.one)) (K.mul K.one K.zero)
  lib_ring

theorem kun_sum_23 : corr K (SCBExtDiag1.dT K) 2 3 = K.add (K.add (pk K 0 2 3) (pk K 1 2 3)) (pk K 2 2 3) := by
  rw [SCBExtDiag1.diag_23 K]
  show K.zero = K.add (K.add (K.mul K.zero K.zero) (K.mul K.zero K.one)) (K.mul K.zero K.zero)
  lib_ring

theorem kun_sum_30 : corr K (SCBExtDiag1.dT K) 3 0 = K.add (K.add (pk K 0 3 0) (pk K 1 3 0)) (pk K 2 3 0) := by
  rw [SCBExtDiag1.diag_30 K]
  show K.zero = K.add (K.add (K.mul K.zero K.zero) (K.mul K.zero K.zero)) (K.mul K.zero K.one)
  lib_ring

theorem kun_sum_31 : corr K (SCBExtDiag1.dT K) 3 1 = K.add (K.add (pk K 0 3 1) (pk K 1 3 1)) (pk K 2 3 1) := by
  rw [SCBExtDiag1.diag_31 K]
  show K.zero = K.add (K.add (K.mul K.zero K.zero) (K.mul K.zero K.zero)) (K.mul K.zero K.one)
  lib_ring

theorem kun_sum_32 : corr K (SCBExtDiag1.dT K) 3 2 = K.add (K.add (pk K 0 3 2) (pk K 1 3 2)) (pk K 2 3 2) := by
  rw [SCBExtDiag1.diag_32 K]
  show K.zero = K.add (K.add (K.mul K.zero K.zero) (K.mul K.zero K.zero)) (K.mul K.zero K.one)
  lib_ring

theorem kun_sum_33 : corr K (SCBExtDiag1.dT K) 3 3 = K.add (K.add (pk K 0 3 3) (pk K 1 3 3)) (pk K 2 3 3) := by
  rw [SCBExtDiag1.diag_33 K]
  show K.one = K.add (K.add (K.mul K.one K.zero) (K.mul K.one K.zero)) (K.mul K.one K.one)
  lib_ring

theorem idem_0_00 : (K.add (K.add (K.add (K.mul (pk K 0 0 0) (pk K 0 0 0)) (K.mul (pk K 0 0 1) (pk K 0 1 0))) (K.mul (pk K 0 0 2) (pk K 0 2 0))) (K.mul (pk K 0 0 3) (pk K 0 3 0))) = (pk K 0 0 0) := by
  show (K.add (K.add (K.add (K.mul (K.mul K.one K.one) (K.mul K.one K.one)) (K.mul (K.mul K.zero K.one) (K.mul K.zero K.zero))) (K.mul (K.mul K.zero K.one) (K.mul K.zero K.zero))) (K.mul (K.mul K.zero K.one) (K.mul K.zero K.zero))) = (K.mul K.one K.one)
  lib_ring

theorem idem_0_01 : (K.add (K.add (K.add (K.mul (pk K 0 0 0) (pk K 0 0 1)) (K.mul (pk K 0 0 1) (pk K 0 1 1))) (K.mul (pk K 0 0 2) (pk K 0 2 1))) (K.mul (pk K 0 0 3) (pk K 0 3 1))) = (pk K 0 0 1) := by
  show (K.add (K.add (K.add (K.mul (K.mul K.one K.one) (K.mul K.zero K.one)) (K.mul (K.mul K.zero K.one) (K.mul K.one K.zero))) (K.mul (K.mul K.zero K.one) (K.mul K.zero K.zero))) (K.mul (K.mul K.zero K.one) (K.mul K.zero K.zero))) = (K.mul K.zero K.one)
  lib_ring

theorem idem_0_02 : (K.add (K.add (K.add (K.mul (pk K 0 0 0) (pk K 0 0 2)) (K.mul (pk K 0 0 1) (pk K 0 1 2))) (K.mul (pk K 0 0 2) (pk K 0 2 2))) (K.mul (pk K 0 0 3) (pk K 0 3 2))) = (pk K 0 0 2) := by
  show (K.add (K.add (K.add (K.mul (K.mul K.one K.one) (K.mul K.zero K.one)) (K.mul (K.mul K.zero K.one) (K.mul K.zero K.zero))) (K.mul (K.mul K.zero K.one) (K.mul K.one K.zero))) (K.mul (K.mul K.zero K.one) (K.mul K.zero K.zero))) = (K.mul K.zero K.one)
  lib_ring

theorem idem_0_03 : (K.add (K.add (K.add (K.mul (pk K 0 0 0) (pk K 0 0 3)) (K.mul (pk K 0 0 1) (pk K 0 1 3))) (K.mul (pk K 0 0 2) (pk K 0 2 3))) (K.mul (pk K 0 0 3) (pk K 0 3 3))) = (pk K 0 0 3) := by
  show (K.add (K.add (K.add (K.mul (K.mul K.one K.one) (K.mul K.zero K.one)) (K.mul (K.mul K.zero K.one) (K.mul K.zero K.zero))) (K.mul (K.mul K.zero K.one) (K.mul K.zero K.zero))) (K.mul (K.mul K.zero K.one) (K.mul K.one K.zero))) = (K.mul K.zero K.one)
  lib_ring

theorem idem_0_10 : (K.add (K.add (K.add (K.mul (pk K 0 1 0) (pk K 0 0 0)) (K.mul (pk K 0 1 1) (pk K 0 1 0))) (K.mul (pk K 0 1 2) (pk K 0 2 0))) (K.mul (pk K 0 1 3) (pk K 0 3 0))) = (pk K 0 1 0) := by
  show (K.add (K.add (K.add (K.mul (K.mul K.zero K.zero) (K.mul K.one K.one)) (K.mul (K.mul K.one K.zero) (K.mul K.zero K.zero))) (K.mul (K.mul K.zero K.zero) (K.mul K.zero K.zero))) (K.mul (K.mul K.zero K.zero) (K.mul K.zero K.zero))) = (K.mul K.zero K.zero)
  lib_ring

theorem idem_0_11 : (K.add (K.add (K.add (K.mul (pk K 0 1 0) (pk K 0 0 1)) (K.mul (pk K 0 1 1) (pk K 0 1 1))) (K.mul (pk K 0 1 2) (pk K 0 2 1))) (K.mul (pk K 0 1 3) (pk K 0 3 1))) = (pk K 0 1 1) := by
  show (K.add (K.add (K.add (K.mul (K.mul K.zero K.zero) (K.mul K.zero K.one)) (K.mul (K.mul K.one K.zero) (K.mul K.one K.zero))) (K.mul (K.mul K.zero K.zero) (K.mul K.zero K.zero))) (K.mul (K.mul K.zero K.zero) (K.mul K.zero K.zero))) = (K.mul K.one K.zero)
  lib_ring

theorem idem_0_12 : (K.add (K.add (K.add (K.mul (pk K 0 1 0) (pk K 0 0 2)) (K.mul (pk K 0 1 1) (pk K 0 1 2))) (K.mul (pk K 0 1 2) (pk K 0 2 2))) (K.mul (pk K 0 1 3) (pk K 0 3 2))) = (pk K 0 1 2) := by
  show (K.add (K.add (K.add (K.mul (K.mul K.zero K.zero) (K.mul K.zero K.one)) (K.mul (K.mul K.one K.zero) (K.mul K.zero K.zero))) (K.mul (K.mul K.zero K.zero) (K.mul K.one K.zero))) (K.mul (K.mul K.zero K.zero) (K.mul K.zero K.zero))) = (K.mul K.zero K.zero)
  lib_ring

theorem idem_0_13 : (K.add (K.add (K.add (K.mul (pk K 0 1 0) (pk K 0 0 3)) (K.mul (pk K 0 1 1) (pk K 0 1 3))) (K.mul (pk K 0 1 2) (pk K 0 2 3))) (K.mul (pk K 0 1 3) (pk K 0 3 3))) = (pk K 0 1 3) := by
  show (K.add (K.add (K.add (K.mul (K.mul K.zero K.zero) (K.mul K.zero K.one)) (K.mul (K.mul K.one K.zero) (K.mul K.zero K.zero))) (K.mul (K.mul K.zero K.zero) (K.mul K.zero K.zero))) (K.mul (K.mul K.zero K.zero) (K.mul K.one K.zero))) = (K.mul K.zero K.zero)
  lib_ring

theorem idem_0_20 : (K.add (K.add (K.add (K.mul (pk K 0 2 0) (pk K 0 0 0)) (K.mul (pk K 0 2 1) (pk K 0 1 0))) (K.mul (pk K 0 2 2) (pk K 0 2 0))) (K.mul (pk K 0 2 3) (pk K 0 3 0))) = (pk K 0 2 0) := by
  show (K.add (K.add (K.add (K.mul (K.mul K.zero K.zero) (K.mul K.one K.one)) (K.mul (K.mul K.zero K.zero) (K.mul K.zero K.zero))) (K.mul (K.mul K.one K.zero) (K.mul K.zero K.zero))) (K.mul (K.mul K.zero K.zero) (K.mul K.zero K.zero))) = (K.mul K.zero K.zero)
  lib_ring

theorem idem_0_21 : (K.add (K.add (K.add (K.mul (pk K 0 2 0) (pk K 0 0 1)) (K.mul (pk K 0 2 1) (pk K 0 1 1))) (K.mul (pk K 0 2 2) (pk K 0 2 1))) (K.mul (pk K 0 2 3) (pk K 0 3 1))) = (pk K 0 2 1) := by
  show (K.add (K.add (K.add (K.mul (K.mul K.zero K.zero) (K.mul K.zero K.one)) (K.mul (K.mul K.zero K.zero) (K.mul K.one K.zero))) (K.mul (K.mul K.one K.zero) (K.mul K.zero K.zero))) (K.mul (K.mul K.zero K.zero) (K.mul K.zero K.zero))) = (K.mul K.zero K.zero)
  lib_ring

theorem idem_0_22 : (K.add (K.add (K.add (K.mul (pk K 0 2 0) (pk K 0 0 2)) (K.mul (pk K 0 2 1) (pk K 0 1 2))) (K.mul (pk K 0 2 2) (pk K 0 2 2))) (K.mul (pk K 0 2 3) (pk K 0 3 2))) = (pk K 0 2 2) := by
  show (K.add (K.add (K.add (K.mul (K.mul K.zero K.zero) (K.mul K.zero K.one)) (K.mul (K.mul K.zero K.zero) (K.mul K.zero K.zero))) (K.mul (K.mul K.one K.zero) (K.mul K.one K.zero))) (K.mul (K.mul K.zero K.zero) (K.mul K.zero K.zero))) = (K.mul K.one K.zero)
  lib_ring

theorem idem_0_23 : (K.add (K.add (K.add (K.mul (pk K 0 2 0) (pk K 0 0 3)) (K.mul (pk K 0 2 1) (pk K 0 1 3))) (K.mul (pk K 0 2 2) (pk K 0 2 3))) (K.mul (pk K 0 2 3) (pk K 0 3 3))) = (pk K 0 2 3) := by
  show (K.add (K.add (K.add (K.mul (K.mul K.zero K.zero) (K.mul K.zero K.one)) (K.mul (K.mul K.zero K.zero) (K.mul K.zero K.zero))) (K.mul (K.mul K.one K.zero) (K.mul K.zero K.zero))) (K.mul (K.mul K.zero K.zero) (K.mul K.one K.zero))) = (K.mul K.zero K.zero)
  lib_ring

theorem idem_0_30 : (K.add (K.add (K.add (K.mul (pk K 0 3 0) (pk K 0 0 0)) (K.mul (pk K 0 3 1) (pk K 0 1 0))) (K.mul (pk K 0 3 2) (pk K 0 2 0))) (K.mul (pk K 0 3 3) (pk K 0 3 0))) = (pk K 0 3 0) := by
  show (K.add (K.add (K.add (K.mul (K.mul K.zero K.zero) (K.mul K.one K.one)) (K.mul (K.mul K.zero K.zero) (K.mul K.zero K.zero))) (K.mul (K.mul K.zero K.zero) (K.mul K.zero K.zero))) (K.mul (K.mul K.one K.zero) (K.mul K.zero K.zero))) = (K.mul K.zero K.zero)
  lib_ring

theorem idem_0_31 : (K.add (K.add (K.add (K.mul (pk K 0 3 0) (pk K 0 0 1)) (K.mul (pk K 0 3 1) (pk K 0 1 1))) (K.mul (pk K 0 3 2) (pk K 0 2 1))) (K.mul (pk K 0 3 3) (pk K 0 3 1))) = (pk K 0 3 1) := by
  show (K.add (K.add (K.add (K.mul (K.mul K.zero K.zero) (K.mul K.zero K.one)) (K.mul (K.mul K.zero K.zero) (K.mul K.one K.zero))) (K.mul (K.mul K.zero K.zero) (K.mul K.zero K.zero))) (K.mul (K.mul K.one K.zero) (K.mul K.zero K.zero))) = (K.mul K.zero K.zero)
  lib_ring

theorem idem_0_32 : (K.add (K.add (K.add (K.mul (pk K 0 3 0) (pk K 0 0 2)) (K.mul (pk K 0 3 1) (pk K 0 1 2))) (K.mul (pk K 0 3 2) (pk K 0 2 2))) (K.mul (pk K 0 3 3) (pk K 0 3 2))) = (pk K 0 3 2) := by
  show (K.add (K.add (K.add (K.mul (K.mul K.zero K.zero) (K.mul K.zero K.one)) (K.mul (K.mul K.zero K.zero) (K.mul K.zero K.zero))) (K.mul (K.mul K.zero K.zero) (K.mul K.one K.zero))) (K.mul (K.mul K.one K.zero) (K.mul K.zero K.zero))) = (K.mul K.zero K.zero)
  lib_ring

theorem idem_0_33 : (K.add (K.add (K.add (K.mul (pk K 0 3 0) (pk K 0 0 3)) (K.mul (pk K 0 3 1) (pk K 0 1 3))) (K.mul (pk K 0 3 2) (pk K 0 2 3))) (K.mul (pk K 0 3 3) (pk K 0 3 3))) = (pk K 0 3 3) := by
  show (K.add (K.add (K.add (K.mul (K.mul K.zero K.zero) (K.mul K.zero K.one)) (K.mul (K.mul K.zero K.zero) (K.mul K.zero K.zero))) (K.mul (K.mul K.zero K.zero) (K.mul K.zero K.zero))) (K.mul (K.mul K.one K.zero) (K.mul K.one K.zero))) = (K.mul K.one K.zero)
  lib_ring

theorem idem_1_00 : (K.add (K.add (K.add (K.mul (pk K 1 0 0) (pk K 1 0 0)) (K.mul (pk K 1 0 1) (pk K 1 1 0))) (K.mul (pk K 1 0 2) (pk K 1 2 0))) (K.mul (pk K 1 0 3) (pk K 1 3 0))) = (pk K 1 0 0) := by
  show (K.add (K.add (K.add (K.mul (K.mul K.one K.zero) (K.mul K.one K.zero)) (K.mul (K.mul K.zero K.zero) (K.mul K.zero K.one))) (K.mul (K.mul K.zero K.zero) (K.mul K.zero K.one))) (K.mul (K.mul K.zero K.zero) (K.mul K.zero K.zero))) = (K.mul K.one K.zero)
  lib_ring

theorem idem_1_01 : (K.add (K.add (K.add (K.mul (pk K 1 0 0) (pk K 1 0 1)) (K.mul (pk K 1 0 1) (pk K 1 1 1))) (K.mul (pk K 1 0 2) (pk K 1 2 1))) (K.mul (pk K 1 0 3) (pk K 1 3 1))) = (pk K 1 0 1) := by
  show (K.add (K.add (K.add (K.mul (K.mul K.one K.zero) (K.mul K.zero K.zero)) (K.mul (K.mul K.zero K.zero) (K.mul K.one K.one))) (K.mul (K.mul K.zero K.zero) (K.mul K.zero K.one))) (K.mul (K.mul K.zero K.zero) (K.mul K.zero K.zero))) = (K.mul K.zero K.zero)
  lib_ring

theorem idem_1_02 : (K.add (K.add (K.add (K.mul (pk K 1 0 0) (pk K 1 0 2)) (K.mul (pk K 1 0 1) (pk K 1 1 2))) (K.mul (pk K 1 0 2) (pk K 1 2 2))) (K.mul (pk K 1 0 3) (pk K 1 3 2))) = (pk K 1 0 2) := by
  show (K.add (K.add (K.add (K.mul (K.mul K.one K.zero) (K.mul K.zero K.zero)) (K.mul (K.mul K.zero K.zero) (K.mul K.zero K.one))) (K.mul (K.mul K.zero K.zero) (K.mul K.one K.one))) (K.mul (K.mul K.zero K.zero) (K.mul K.zero K.zero))) = (K.mul K.zero K.zero)
  lib_ring

theorem idem_1_03 : (K.add (K.add (K.add (K.mul (pk K 1 0 0) (pk K 1 0 3)) (K.mul (pk K 1 0 1) (pk K 1 1 3))) (K.mul (pk K 1 0 2) (pk K 1 2 3))) (K.mul (pk K 1 0 3) (pk K 1 3 3))) = (pk K 1 0 3) := by
  show (K.add (K.add (K.add (K.mul (K.mul K.one K.zero) (K.mul K.zero K.zero)) (K.mul (K.mul K.zero K.zero) (K.mul K.zero K.one))) (K.mul (K.mul K.zero K.zero) (K.mul K.zero K.one))) (K.mul (K.mul K.zero K.zero) (K.mul K.one K.zero))) = (K.mul K.zero K.zero)
  lib_ring

theorem idem_1_10 : (K.add (K.add (K.add (K.mul (pk K 1 1 0) (pk K 1 0 0)) (K.mul (pk K 1 1 1) (pk K 1 1 0))) (K.mul (pk K 1 1 2) (pk K 1 2 0))) (K.mul (pk K 1 1 3) (pk K 1 3 0))) = (pk K 1 1 0) := by
  show (K.add (K.add (K.add (K.mul (K.mul K.zero K.one) (K.mul K.one K.zero)) (K.mul (K.mul K.one K.one) (K.mul K.zero K.one))) (K.mul (K.mul K.zero K.one) (K.mul K.zero K.one))) (K.mul (K.mul K.zero K.one) (K.mul K.zero K.zero))) = (K.mul K.zero K.one)
  lib_ring

theorem idem_1_11 : (K.add (K.add (K.add (K.mul (pk K 1 1 0) (pk K 1 0 1)) (K.mul (pk K 1 1 1) (pk K 1 1 1))) (K.mul (pk K 1 1 2) (pk K 1 2 1))) (K.mul (pk K 1 1 3) (pk K 1 3 1))) = (pk K 1 1 1) := by
  show (K.add (K.add (K.add (K.mul (K.mul K.zero K.one) (K.mul K.zero K.zero)) (K.mul (K.mul K.one K.one) (K.mul K.one K.one))) (K.mul (K.mul K.zero K.one) (K.mul K.zero K.one))) (K.mul (K.mul K.zero K.one) (K.mul K.zero K.zero))) = (K.mul K.one K.one)
  lib_ring

theorem idem_1_12 : (K.add (K.add (K.add (K.mul (pk K 1 1 0) (pk K 1 0 2)) (K.mul (pk K 1 1 1) (pk K 1 1 2))) (K.mul (pk K 1 1 2) (pk K 1 2 2))) (K.mul (pk K 1 1 3) (pk K 1 3 2))) = (pk K 1 1 2) := by
  show (K.add (K.add (K.add (K.mul (K.mul K.zero K.one) (K.mul K.zero K.zero)) (K.mul (K.mul K.one K.one) (K.mul K.zero K.one))) (K.mul (K.mul K.zero K.one) (K.mul K.one K.one))) (K.mul (K.mul K.zero K.one) (K.mul K.zero K.zero))) = (K.mul K.zero K.one)
  lib_ring

theorem idem_1_13 : (K.add (K.add (K.add (K.mul (pk K 1 1 0) (pk K 1 0 3)) (K.mul (pk K 1 1 1) (pk K 1 1 3))) (K.mul (pk K 1 1 2) (pk K 1 2 3))) (K.mul (pk K 1 1 3) (pk K 1 3 3))) = (pk K 1 1 3) := by
  show (K.add (K.add (K.add (K.mul (K.mul K.zero K.one) (K.mul K.zero K.zero)) (K.mul (K.mul K.one K.one) (K.mul K.zero K.one))) (K.mul (K.mul K.zero K.one) (K.mul K.zero K.one))) (K.mul (K.mul K.zero K.one) (K.mul K.one K.zero))) = (K.mul K.zero K.one)
  lib_ring

theorem idem_1_20 : (K.add (K.add (K.add (K.mul (pk K 1 2 0) (pk K 1 0 0)) (K.mul (pk K 1 2 1) (pk K 1 1 0))) (K.mul (pk K 1 2 2) (pk K 1 2 0))) (K.mul (pk K 1 2 3) (pk K 1 3 0))) = (pk K 1 2 0) := by
  show (K.add (K.add (K.add (K.mul (K.mul K.zero K.one) (K.mul K.one K.zero)) (K.mul (K.mul K.zero K.one) (K.mul K.zero K.one))) (K.mul (K.mul K.one K.one) (K.mul K.zero K.one))) (K.mul (K.mul K.zero K.one) (K.mul K.zero K.zero))) = (K.mul K.zero K.one)
  lib_ring

theorem idem_1_21 : (K.add (K.add (K.add (K.mul (pk K 1 2 0) (pk K 1 0 1)) (K.mul (pk K 1 2 1) (pk K 1 1 1))) (K.mul (pk K 1 2 2) (pk K 1 2 1))) (K.mul (pk K 1 2 3) (pk K 1 3 1))) = (pk K 1 2 1) := by
  show (K.add (K.add (K.add (K.mul (K.mul K.zero K.one) (K.mul K.zero K.zero)) (K.mul (K.mul K.zero K.one) (K.mul K.one K.one))) (K.mul (K.mul K.one K.one) (K.mul K.zero K.one))) (K.mul (K.mul K.zero K.one) (K.mul K.zero K.zero))) = (K.mul K.zero K.one)
  lib_ring

theorem idem_1_22 : (K.add (K.add (K.add (K.mul (pk K 1 2 0) (pk K 1 0 2)) (K.mul (pk K 1 2 1) (pk K 1 1 2))) (K.mul (pk K 1 2 2) (pk K 1 2 2))) (K.mul (pk K 1 2 3) (pk K 1 3 2))) = (pk K 1 2 2) := by
  show (K.add (K.add (K.add (K.mul (K.mul K.zero K.one) (K.mul K.zero K.zero)) (K.mul (K.mul K.zero K.one) (K.mul K.zero K.one))) (K.mul (K.mul K.one K.one) (K.mul K.one K.one))) (K.mul (K.mul K.zero K.one) (K.mul K.zero K.zero))) = (K.mul K.one K.one)
  lib_ring

theorem idem_1_23 : (K.add (K.add (K.add (K.mul (pk K 1 2 0) (pk K 1 0 3)) (K.mul (pk K 1 2 1) (pk K 1 1 3))) (K.mul (pk K 1 2 2) (pk K 1 2 3))) (K.mul (pk K 1 2 3) (pk K 1 3 3))) = (pk K 1 2 3) := by
  show (K.add (K.add (K.add (K.mul (K.mul K.zero K.one) (K.mul K.zero K.zero)) (K.mul (K.mul K.zero K.one) (K.mul K.zero K.one))) (K.mul (K.mul K.one K.one) (K.mul K.zero K.one))) (K.mul (K.mul K.zero K.one) (K.mul K.one K.zero))) = (K.mul K.zero K.one)
  lib_ring

theorem idem_1_30 : (K.add (K.add (K.add (K.mul (pk K 1 3 0) (pk K 1 0 0)) (K.mul (pk K 1 3 1) (pk K 1 1 0))) (K.mul (pk K 1 3 2) (pk K 1 2 0))) (K.mul (pk K 1 3 3) (pk K 1 3 0))) = (pk K 1 3 0) := by
  show (K.add (K.add (K.add (K.mul (K.mul K.zero K.zero) (K.mul K.one K.zero)) (K.mul (K.mul K.zero K.zero) (K.mul K.zero K.one))) (K.mul (K.mul K.zero K.zero) (K.mul K.zero K.one))) (K.mul (K.mul K.one K.zero) (K.mul K.zero K.zero))) = (K.mul K.zero K.zero)
  lib_ring

theorem idem_1_31 : (K.add (K.add (K.add (K.mul (pk K 1 3 0) (pk K 1 0 1)) (K.mul (pk K 1 3 1) (pk K 1 1 1))) (K.mul (pk K 1 3 2) (pk K 1 2 1))) (K.mul (pk K 1 3 3) (pk K 1 3 1))) = (pk K 1 3 1) := by
  show (K.add (K.add (K.add (K.mul (K.mul K.zero K.zero) (K.mul K.zero K.zero)) (K.mul (K.mul K.zero K.zero) (K.mul K.one K.one))) (K.mul (K.mul K.zero K.zero) (K.mul K.zero K.one))) (K.mul (K.mul K.one K.zero) (K.mul K.zero K.zero))) = (K.mul K.zero K.zero)
  lib_ring

theorem idem_1_32 : (K.add (K.add (K.add (K.mul (pk K 1 3 0) (pk K 1 0 2)) (K.mul (pk K 1 3 1) (pk K 1 1 2))) (K.mul (pk K 1 3 2) (pk K 1 2 2))) (K.mul (pk K 1 3 3) (pk K 1 3 2))) = (pk K 1 3 2) := by
  show (K.add (K.add (K.add (K.mul (K.mul K.zero K.zero) (K.mul K.zero K.zero)) (K.mul (K.mul K.zero K.zero) (K.mul K.zero K.one))) (K.mul (K.mul K.zero K.zero) (K.mul K.one K.one))) (K.mul (K.mul K.one K.zero) (K.mul K.zero K.zero))) = (K.mul K.zero K.zero)
  lib_ring

theorem idem_1_33 : (K.add (K.add (K.add (K.mul (pk K 1 3 0) (pk K 1 0 3)) (K.mul (pk K 1 3 1) (pk K 1 1 3))) (K.mul (pk K 1 3 2) (pk K 1 2 3))) (K.mul (pk K 1 3 3) (pk K 1 3 3))) = (pk K 1 3 3) := by
  show (K.add (K.add (K.add (K.mul (K.mul K.zero K.zero) (K.mul K.zero K.zero)) (K.mul (K.mul K.zero K.zero) (K.mul K.zero K.one))) (K.mul (K.mul K.zero K.zero) (K.mul K.zero K.one))) (K.mul (K.mul K.one K.zero) (K.mul K.one K.zero))) = (K.mul K.one K.zero)
  lib_ring

theorem idem_2_00 : (K.add (K.add (K.add (K.mul (pk K 2 0 0) (pk K 2 0 0)) (K.mul (pk K 2 0 1) (pk K 2 1 0))) (K.mul (pk K 2 0 2) (pk K 2 2 0))) (K.mul (pk K 2 0 3) (pk K 2 3 0))) = (pk K 2 0 0) := by
  show (K.add (K.add (K.add (K.mul (K.mul K.one K.zero) (K.mul K.one K.zero)) (K.mul (K.mul K.zero K.zero) (K.mul K.zero K.zero))) (K.mul (K.mul K.zero K.zero) (K.mul K.zero K.zero))) (K.mul (K.mul K.zero K.zero) (K.mul K.zero K.one))) = (K.mul K.one K.zero)
  lib_ring

theorem idem_2_01 : (K.add (K.add (K.add (K.mul (pk K 2 0 0) (pk K 2 0 1)) (K.mul (pk K 2 0 1) (pk K 2 1 1))) (K.mul (pk K 2 0 2) (pk K 2 2 1))) (K.mul (pk K 2 0 3) (pk K 2 3 1))) = (pk K 2 0 1) := by
  show (K.add (K.add (K.add (K.mul (K.mul K.one K.zero) (K.mul K.zero K.zero)) (K.mul (K.mul K.zero K.zero) (K.mul K.one K.zero))) (K.mul (K.mul K.zero K.zero) (K.mul K.zero K.zero))) (K.mul (K.mul K.zero K.zero) (K.mul K.zero K.one))) = (K.mul K.zero K.zero)
  lib_ring

theorem idem_2_02 : (K.add (K.add (K.add (K.mul (pk K 2 0 0) (pk K 2 0 2)) (K.mul (pk K 2 0 1) (pk K 2 1 2))) (K.mul (pk K 2 0 2) (pk K 2 2 2))) (K.mul (pk K 2 0 3) (pk K 2 3 2))) = (pk K 2 0 2) := by
  show (K.add (K.add (K.add (K.mul (K.mul K.one K.zero) (K.mul K.zero K.zero)) (K.mul (K.mul K.zero K.zero) (K.mul K.zero K.zero))) (K.mul (K.mul K.zero K.zero) (K.mul K.one K.zero))) (K.mul (K.mul K.zero K.zero) (K.mul K.zero K.one))) = (K.mul K.zero K.zero)
  lib_ring

theorem idem_2_03 : (K.add (K.add (K.add (K.mul (pk K 2 0 0) (pk K 2 0 3)) (K.mul (pk K 2 0 1) (pk K 2 1 3))) (K.mul (pk K 2 0 2) (pk K 2 2 3))) (K.mul (pk K 2 0 3) (pk K 2 3 3))) = (pk K 2 0 3) := by
  show (K.add (K.add (K.add (K.mul (K.mul K.one K.zero) (K.mul K.zero K.zero)) (K.mul (K.mul K.zero K.zero) (K.mul K.zero K.zero))) (K.mul (K.mul K.zero K.zero) (K.mul K.zero K.zero))) (K.mul (K.mul K.zero K.zero) (K.mul K.one K.one))) = (K.mul K.zero K.zero)
  lib_ring

theorem idem_2_10 : (K.add (K.add (K.add (K.mul (pk K 2 1 0) (pk K 2 0 0)) (K.mul (pk K 2 1 1) (pk K 2 1 0))) (K.mul (pk K 2 1 2) (pk K 2 2 0))) (K.mul (pk K 2 1 3) (pk K 2 3 0))) = (pk K 2 1 0) := by
  show (K.add (K.add (K.add (K.mul (K.mul K.zero K.zero) (K.mul K.one K.zero)) (K.mul (K.mul K.one K.zero) (K.mul K.zero K.zero))) (K.mul (K.mul K.zero K.zero) (K.mul K.zero K.zero))) (K.mul (K.mul K.zero K.zero) (K.mul K.zero K.one))) = (K.mul K.zero K.zero)
  lib_ring

theorem idem_2_11 : (K.add (K.add (K.add (K.mul (pk K 2 1 0) (pk K 2 0 1)) (K.mul (pk K 2 1 1) (pk K 2 1 1))) (K.mul (pk K 2 1 2) (pk K 2 2 1))) (K.mul (pk K 2 1 3) (pk K 2 3 1))) = (pk K 2 1 1) := by
  show (K.add (K.add (K.add (K.mul (K.mul K.zero K.zero) (K.mul K.zero K.zero)) (K.mul (K.mul K.one K.zero) (K.mul K.one K.zero))) (K.mul (K.mul K.zero K.zero) (K.mul K.zero K.zero))) (K.mul (K.mul K.zero K.zero) (K.mul K.zero K.one))) = (K.mul K.one K.zero)
  lib_ring

theorem idem_2_12 : (K.add (K.add (K.add (K.mul (pk K 2 1 0) (pk K 2 0 2)) (K.mul (pk K 2 1 1) (pk K 2 1 2))) (K.mul (pk K 2 1 2) (pk K 2 2 2))) (K.mul (pk K 2 1 3) (pk K 2 3 2))) = (pk K 2 1 2) := by
  show (K.add (K.add (K.add (K.mul (K.mul K.zero K.zero) (K.mul K.zero K.zero)) (K.mul (K.mul K.one K.zero) (K.mul K.zero K.zero))) (K.mul (K.mul K.zero K.zero) (K.mul K.one K.zero))) (K.mul (K.mul K.zero K.zero) (K.mul K.zero K.one))) = (K.mul K.zero K.zero)
  lib_ring

theorem idem_2_13 : (K.add (K.add (K.add (K.mul (pk K 2 1 0) (pk K 2 0 3)) (K.mul (pk K 2 1 1) (pk K 2 1 3))) (K.mul (pk K 2 1 2) (pk K 2 2 3))) (K.mul (pk K 2 1 3) (pk K 2 3 3))) = (pk K 2 1 3) := by
  show (K.add (K.add (K.add (K.mul (K.mul K.zero K.zero) (K.mul K.zero K.zero)) (K.mul (K.mul K.one K.zero) (K.mul K.zero K.zero))) (K.mul (K.mul K.zero K.zero) (K.mul K.zero K.zero))) (K.mul (K.mul K.zero K.zero) (K.mul K.one K.one))) = (K.mul K.zero K.zero)
  lib_ring

theorem idem_2_20 : (K.add (K.add (K.add (K.mul (pk K 2 2 0) (pk K 2 0 0)) (K.mul (pk K 2 2 1) (pk K 2 1 0))) (K.mul (pk K 2 2 2) (pk K 2 2 0))) (K.mul (pk K 2 2 3) (pk K 2 3 0))) = (pk K 2 2 0) := by
  show (K.add (K.add (K.add (K.mul (K.mul K.zero K.zero) (K.mul K.one K.zero)) (K.mul (K.mul K.zero K.zero) (K.mul K.zero K.zero))) (K.mul (K.mul K.one K.zero) (K.mul K.zero K.zero))) (K.mul (K.mul K.zero K.zero) (K.mul K.zero K.one))) = (K.mul K.zero K.zero)
  lib_ring

theorem idem_2_21 : (K.add (K.add (K.add (K.mul (pk K 2 2 0) (pk K 2 0 1)) (K.mul (pk K 2 2 1) (pk K 2 1 1))) (K.mul (pk K 2 2 2) (pk K 2 2 1))) (K.mul (pk K 2 2 3) (pk K 2 3 1))) = (pk K 2 2 1) := by
  show (K.add (K.add (K.add (K.mul (K.mul K.zero K.zero) (K.mul K.zero K.zero)) (K.mul (K.mul K.zero K.zero) (K.mul K.one K.zero))) (K.mul (K.mul K.one K.zero) (K.mul K.zero K.zero))) (K.mul (K.mul K.zero K.zero) (K.mul K.zero K.one))) = (K.mul K.zero K.zero)
  lib_ring

theorem idem_2_22 : (K.add (K.add (K.add (K.mul (pk K 2 2 0) (pk K 2 0 2)) (K.mul (pk K 2 2 1) (pk K 2 1 2))) (K.mul (pk K 2 2 2) (pk K 2 2 2))) (K.mul (pk K 2 2 3) (pk K 2 3 2))) = (pk K 2 2 2) := by
  show (K.add (K.add (K.add (K.mul (K.mul K.zero K.zero) (K.mul K.zero K.zero)) (K.mul (K.mul K.zero K.zero) (K.mul K.zero K.zero))) (K.mul (K.mul K.one K.zero) (K.mul K.one K.zero))) (K.mul (K.mul K.zero K.zero) (K.mul K.zero K.one))) = (K.mul K.one K.zero)
  lib_ring

theorem idem_2_23 : (K.add (K.add (K.add (K.mul (pk K 2 2 0) (pk K 2 0 3)) (K.mul (pk K 2 2 1) (pk K 2 1 3))) (K.mul (pk K 2 2 2) (pk K 2 2 3))) (K.mul (pk K 2 2 3) (pk K 2 3 3))) = (pk K 2 2 3) := by
  show (K.add (K.add (K.add (K.mul (K.mul K.zero K.zero) (K.mul K.zero K.zero)) (K.mul (K.mul K.zero K.zero) (K.mul K.zero K.zero))) (K.mul (K.mul K.one K.zero) (K.mul K.zero K.zero))) (K.mul (K.mul K.zero K.zero) (K.mul K.one K.one))) = (K.mul K.zero K.zero)
  lib_ring

theorem idem_2_30 : (K.add (K.add (K.add (K.mul (pk K 2 3 0) (pk K 2 0 0)) (K.mul (pk K 2 3 1) (pk K 2 1 0))) (K.mul (pk K 2 3 2) (pk K 2 2 0))) (K.mul (pk K 2 3 3) (pk K 2 3 0))) = (pk K 2 3 0) := by
  show (K.add (K.add (K.add (K.mul (K.mul K.zero K.one) (K.mul K.one K.zero)) (K.mul (K.mul K.zero K.one) (K.mul K.zero K.zero))) (K.mul (K.mul K.zero K.one) (K.mul K.zero K.zero))) (K.mul (K.mul K.one K.one) (K.mul K.zero K.one))) = (K.mul K.zero K.one)
  lib_ring

theorem idem_2_31 : (K.add (K.add (K.add (K.mul (pk K 2 3 0) (pk K 2 0 1)) (K.mul (pk K 2 3 1) (pk K 2 1 1))) (K.mul (pk K 2 3 2) (pk K 2 2 1))) (K.mul (pk K 2 3 3) (pk K 2 3 1))) = (pk K 2 3 1) := by
  show (K.add (K.add (K.add (K.mul (K.mul K.zero K.one) (K.mul K.zero K.zero)) (K.mul (K.mul K.zero K.one) (K.mul K.one K.zero))) (K.mul (K.mul K.zero K.one) (K.mul K.zero K.zero))) (K.mul (K.mul K.one K.one) (K.mul K.zero K.one))) = (K.mul K.zero K.one)
  lib_ring

theorem idem_2_32 : (K.add (K.add (K.add (K.mul (pk K 2 3 0) (pk K 2 0 2)) (K.mul (pk K 2 3 1) (pk K 2 1 2))) (K.mul (pk K 2 3 2) (pk K 2 2 2))) (K.mul (pk K 2 3 3) (pk K 2 3 2))) = (pk K 2 3 2) := by
  show (K.add (K.add (K.add (K.mul (K.mul K.zero K.one) (K.mul K.zero K.zero)) (K.mul (K.mul K.zero K.one) (K.mul K.zero K.zero))) (K.mul (K.mul K.zero K.one) (K.mul K.one K.zero))) (K.mul (K.mul K.one K.one) (K.mul K.zero K.one))) = (K.mul K.zero K.one)
  lib_ring

theorem idem_2_33 : (K.add (K.add (K.add (K.mul (pk K 2 3 0) (pk K 2 0 3)) (K.mul (pk K 2 3 1) (pk K 2 1 3))) (K.mul (pk K 2 3 2) (pk K 2 2 3))) (K.mul (pk K 2 3 3) (pk K 2 3 3))) = (pk K 2 3 3) := by
  show (K.add (K.add (K.add (K.mul (K.mul K.zero K.one) (K.mul K.zero K.zero)) (K.mul (K.mul K.zero K.one) (K.mul K.zero K.zero))) (K.mul (K.mul K.zero K.one) (K.mul K.zero K.zero))) (K.mul (K.mul K.one K.one) (K.mul K.one K.one))) = (K.mul K.one K.one)
  lib_ring

theorem str_proj_0 : (K.add (K.add (K.add (pk K 0 0 0) (K.neg (pk K 0 1 1))) (K.neg (pk K 0 2 2))) (pk K 0 3 3)) = K.one := by
  show (K.add (K.add (K.add (K.mul K.one K.one) (K.neg (K.mul K.one K.zero))) (K.neg (K.mul K.one K.zero))) (K.mul K.one K.zero)) = K.one
  lib_ring

theorem str_proj_1 : (K.add (K.add (K.add (pk K 1 0 0) (K.neg (pk K 1 1 1))) (K.neg (pk K 1 2 2))) (pk K 1 3 3)) = K.neg (K.add K.one K.one) := by
  show (K.add (K.add (K.add (K.mul K.one K.zero) (K.neg (K.mul K.one K.one))) (K.neg (K.mul K.one K.one))) (K.mul K.one K.zero)) = K.neg (K.add K.one K.one)
  lib_ring

theorem str_proj_2 : (K.add (K.add (K.add (pk K 2 0 0) (K.neg (pk K 2 1 1))) (K.neg (pk K 2 2 2))) (pk K 2 3 3)) = K.one := by
  show (K.add (K.add (K.add (K.mul K.one K.zero) (K.neg (K.mul K.one K.zero))) (K.neg (K.mul K.one K.zero))) (K.mul K.one K.one)) = K.one
  lib_ring

end

end SCBExtKunProj1

#print axioms SCBExtKunProj1.kun_sum_00
#print axioms SCBExtKunProj1.kun_sum_01
#print axioms SCBExtKunProj1.kun_sum_02
#print axioms SCBExtKunProj1.kun_sum_03
#print axioms SCBExtKunProj1.kun_sum_10
#print axioms SCBExtKunProj1.kun_sum_11
#print axioms SCBExtKunProj1.kun_sum_12
#print axioms SCBExtKunProj1.kun_sum_13
#print axioms SCBExtKunProj1.kun_sum_20
#print axioms SCBExtKunProj1.kun_sum_21
#print axioms SCBExtKunProj1.kun_sum_22
#print axioms SCBExtKunProj1.kun_sum_23
#print axioms SCBExtKunProj1.kun_sum_30
#print axioms SCBExtKunProj1.kun_sum_31
#print axioms SCBExtKunProj1.kun_sum_32
#print axioms SCBExtKunProj1.kun_sum_33
#print axioms SCBExtKunProj1.idem_0_00
#print axioms SCBExtKunProj1.idem_0_01
#print axioms SCBExtKunProj1.idem_0_02
#print axioms SCBExtKunProj1.idem_0_03
#print axioms SCBExtKunProj1.idem_0_10
#print axioms SCBExtKunProj1.idem_0_11
#print axioms SCBExtKunProj1.idem_0_12
#print axioms SCBExtKunProj1.idem_0_13
#print axioms SCBExtKunProj1.idem_0_20
#print axioms SCBExtKunProj1.idem_0_21
#print axioms SCBExtKunProj1.idem_0_22
#print axioms SCBExtKunProj1.idem_0_23
#print axioms SCBExtKunProj1.idem_0_30
#print axioms SCBExtKunProj1.idem_0_31
#print axioms SCBExtKunProj1.idem_0_32
#print axioms SCBExtKunProj1.idem_0_33
#print axioms SCBExtKunProj1.idem_1_00
#print axioms SCBExtKunProj1.idem_1_01
#print axioms SCBExtKunProj1.idem_1_02
#print axioms SCBExtKunProj1.idem_1_03
#print axioms SCBExtKunProj1.idem_1_10
#print axioms SCBExtKunProj1.idem_1_11
#print axioms SCBExtKunProj1.idem_1_12
#print axioms SCBExtKunProj1.idem_1_13
#print axioms SCBExtKunProj1.idem_1_20
#print axioms SCBExtKunProj1.idem_1_21
#print axioms SCBExtKunProj1.idem_1_22
#print axioms SCBExtKunProj1.idem_1_23
#print axioms SCBExtKunProj1.idem_1_30
#print axioms SCBExtKunProj1.idem_1_31
#print axioms SCBExtKunProj1.idem_1_32
#print axioms SCBExtKunProj1.idem_1_33
#print axioms SCBExtKunProj1.idem_2_00
#print axioms SCBExtKunProj1.idem_2_01
#print axioms SCBExtKunProj1.idem_2_02
#print axioms SCBExtKunProj1.idem_2_03
#print axioms SCBExtKunProj1.idem_2_10
#print axioms SCBExtKunProj1.idem_2_11
#print axioms SCBExtKunProj1.idem_2_12
#print axioms SCBExtKunProj1.idem_2_13
#print axioms SCBExtKunProj1.idem_2_20
#print axioms SCBExtKunProj1.idem_2_21
#print axioms SCBExtKunProj1.idem_2_22
#print axioms SCBExtKunProj1.idem_2_23
#print axioms SCBExtKunProj1.idem_2_30
#print axioms SCBExtKunProj1.idem_2_31
#print axioms SCBExtKunProj1.idem_2_32
#print axioms SCBExtKunProj1.idem_2_33
#print axioms SCBExtKunProj1.str_proj_0
#print axioms SCBExtKunProj1.str_proj_1
#print axioms SCBExtKunProj1.str_proj_2
