/-
  lib/G61R3Binom.lean — T46 shared library (G1421): the G61 r = 3 inequality in the binomial-weight form.

    C2_eq      (k+1)(k+2) = 2 · C(k+2, 2)
    XB, SB     X_k = C(k+2,2) A_k, SB = X ⋆ X
    S_eq       S (weights (k+1)(k+2), G61R3Main) = 4 · SB
    binom_of   (n+2)(n+6) S_n S_(n+2) ≤ (n+1)(n+7) S_(n+1)²  ⇒  the same for SB
    c5_form    the same inequality in the C(n+5,5)-normalized product form P_(n+1)² T_n T_(n+2) ≤ P_n P_(n+2) T_(n+1)²
  (with G61R3Final.g61_r3: SB_n / C(n+5,5) is log-concave for every A ≥ 0 log-concave).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.G61R3Main

namespace LibG61R3Binom
open DetChain LibRing LibSum LibSemi YMChain LibPascalLC

variable {R : Type} (K : CRing R)

theorem C_one : ∀ n, LibBinom.C n 1 = n
  | 0 => rfl
  | n + 1 => by
    show LibBinom.C n 0 + LibBinom.C n 1 = n + 1
    rw [LibBinom.C_zero_right, C_one n, Nat.add_comm]

theorem C2_eq : ∀ k, (k + 1) * (k + 2) = 2 * LibBinom.C (k + 2) 2
  | 0 => rfl
  | k + 1 => by
    show (k + 1 + 1) * (k + 1 + 2) = 2 * (LibBinom.C (k + 2) 1 + LibBinom.C (k + 2) 2)
    rw [C_one, Nat.mul_add 2 (k + 2), ← C2_eq k]
    lib_nat

def XB (A : Nat → R) (k : Nat) : R := K.mul (castN K (LibBinom.C (k + 2) 2)) (A k)
def SB (A : Nat → R) (m : Nat) : R := LibNewton.cv K (XB K A) (XB K A) m

theorem Xw_eq (A : Nat → R) (k : Nat) : LibG61R3Lhs.Xw K A k = K.mul (castN K 2) (XB K A k) := by
  unfold LibG61R3Lhs.Xw XB
  rw [C2_eq, LibRingZ.castN_mul' K 2]
  lib_ring

theorem S_eq (A : Nat → R) (m : Nat) : LibG61R3Main.S K A m = K.mul (castN K 4) (SB K A m) := by
  unfold LibG61R3Main.S SB
  rw [LibMacMahon.cv_as_sum' K m, LibMacMahon.cv_as_sum' K m]
  refine Eq.trans ?_ (mul_sum (toSemi K) (castN K 4) _ _).symm
  exact sum_ext (toSemi K) _ _ (fun j => by
    show K.mul (LibG61R3Lhs.Xw K A j) (LibG61R3Lhs.Xw K A (m - j)) = K.mul (castN K 4) (K.mul (XB K A j) (XB K A (m - j)))
    rw [Xw_eq, Xw_eq]
    lib_ringz) _

theorem binom_of (O : ORing K) (h10 : K.one ≠ K.zero) (A : Nat → R) (n : Nat)
    (h : O.le (K.mul (K.mul (castN K (n + 2)) (castN K (n + 6))) (K.mul (LibG61R3Main.S K A n) (LibG61R3Main.S K A (n + 2))))
      (K.mul (K.mul (castN K (n + 1)) (castN K (n + 7))) (K.mul (LibG61R3Main.S K A (n + 1)) (LibG61R3Main.S K A (n + 1))))) :
    O.le (K.mul (K.mul (castN K (n + 2)) (castN K (n + 6))) (K.mul (SB K A n) (SB K A (n + 2))))
      (K.mul (K.mul (castN K (n + 1)) (castN K (n + 7))) (K.mul (SB K A (n + 1)) (SB K A (n + 1)))) := by
  rw [S_eq, S_eq, S_eq] at h
  have c16 : O.le K.zero (castN K 16) := LibLCHeat.castN_nonneg K O 16
  have h16 : castN K 16 ≠ K.zero := LibNewtonK2.castN_succ_ne_zero K O h10 15
  exact O.pos_cancel _ _ _ c16 h16 (congr_le K O (by lib_ringz) (by lib_ringz) h)

/-- P5 k = (k+1)(k+2)(k+3)(k+4)(k+5) = 120 · C(k+5,5). -/
def P5 (k : Nat) : R :=
  K.mul (K.mul (K.mul (K.mul (castN K (k + 1)) (castN K (k + 2))) (castN K (k + 3))) (castN K (k + 4))) (castN K (k + 5))

/-- C(n+5,5)-normalized form, division free:
    (n+2)(n+6) T_n T_(n+2) ≤ (n+1)(n+7) T_(n+1)²  ⇒  P5(n+1)² T_n T_(n+2) ≤ P5(n) P5(n+2) T_(n+1)². -/
theorem c5_form (O : ORing K) (T : Nat → R) (n : Nat)
    (h : O.le (K.mul (K.mul (castN K (n + 2)) (castN K (n + 6))) (K.mul (T n) (T (n + 2))))
      (K.mul (K.mul (castN K (n + 1)) (castN K (n + 7))) (K.mul (T (n + 1)) (T (n + 1))))) :
    O.le (K.mul (K.mul (P5 K (n + 1)) (P5 K (n + 1))) (K.mul (T n) (T (n + 2))))
      (K.mul (K.mul (P5 K n) (P5 K (n + 2))) (K.mul (T (n + 1)) (T (n + 1)))) := by
  have c := LibLCHeat.castN_nonneg K O
  have q : O.le K.zero (K.mul (K.mul (K.mul (K.mul (castN K (n + 3)) (castN K (n + 3))) (K.mul (castN K (n + 4)) (castN K (n + 4))))
      (K.mul (castN K (n + 5)) (castN K (n + 5)))) (K.mul (castN K (n + 2)) (castN K (n + 6)))) :=
    O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (c _) (c _)) (O.mul_nonneg _ _ (c _) (c _)))
      (O.mul_nonneg _ _ (c _) (c _))) (O.mul_nonneg _ _ (c _) (c _))
  have m := O.mul_le_mul_right _ _ _ h q
  unfold P5
  simp only [LibBinom.castN_add K] at m ⊢
  exact congr_le K O (by lib_ringz) (by lib_ringz) m

end LibG61R3Binom

#print axioms LibG61R3Binom.C_one
#print axioms LibG61R3Binom.C2_eq
#print axioms LibG61R3Binom.Xw_eq
#print axioms LibG61R3Binom.S_eq
#print axioms LibG61R3Binom.binom_of
#print axioms LibG61R3Binom.c5_form
