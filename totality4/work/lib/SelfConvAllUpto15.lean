/-
  lib/SelfConvAllUpto15.lean — T46 shared library (G1412): weighted self-convolution log-concavity for every weight, n <= 15, one form.

  X_k = C(k+m,m) A_k (weight r = m+1), S = X * X (SelfConvRw4.Sw). For A >= 0 with LibDPFin.Inner and 1 != 0:
      (n+2)(2m+n+2) S_n S_(n+2) <= (n+1)(2m+n+3) S_(n+1)^2   for all m and n <= 15,
  i.e. S_n / C(n+2m+1, n) is log-concave there. Collected from SelfConvAllR0 ... SelfConvAllR15 by cancelling
  the positive common factor. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SelfConvAllR0
import lib.SelfConvAllR1
import lib.SelfConvAllR2
import lib.SelfConvAllR3
import lib.SelfConvAllR4
import lib.SelfConvAllR5
import lib.SelfConvAllR6
import lib.SelfConvAllR7
import lib.SelfConvAllR8
import lib.SelfConvAllR9
import lib.SelfConvAllR10
import lib.SelfConvAllR11
import lib.SelfConvAllR12
import lib.SelfConvAllR13
import lib.SelfConvAllR14
import lib.SelfConvAllR15
import lib.LCHeat

namespace LibSelfConvAllUpto15
open DetChain LibRing YMChain LibPascalLC LibSelfConvRw4

variable {R : Type} (K : CRing R) (O : ORing K)

theorem std0 (h10 : K.one ≠ K.zero) (m : Nat) (A : Nat → R) (h0 : ∀ k, O.le K.zero (A k)) (hi : LibDPFin.Inner K O A) :
    O.le (K.mul (castN K ((0 + 2) * (m + m + 0 + 2))) (K.mul (Sw K m A 0) (Sw K m A 2)))
      (K.mul (castN K ((0 + 1) * (m + m + 0 + 3))) (K.mul (Sw K m A 1) (Sw K m A 1))) := by
  have h := LibSelfConvAllR0.all_r0 K O m A (hi 0 1 0)
  have e1 : castN K ((m + m + 2) * (m + m + 2)) = K.mul (castN K (m + 1)) (castN K ((0 + 2) * (m + m + 0 + 2))) := by
    simp only [LibFrob.castN_mul K, LibBinom.castN_add K]; lib_ringz
  have e2 : castN K ((m + m + 3) * (m + 1)) = K.mul (castN K (m + 1)) (castN K ((0 + 1) * (m + m + 0 + 3))) := by
    simp only [LibFrob.castN_mul K, LibBinom.castN_add K]; lib_ringz
  rw [e1, e2] at h
  have p := (LibLCHeat.castN_succ_pos K O h10 m)
  exact O.pos_cancel _ _ _ p.1 p.2 (congr_le K O (by lib_ringz) (by lib_ringz) h)

theorem std1 (h10 : K.one ≠ K.zero) (m : Nat) (A : Nat → R) (h0 : ∀ k, O.le K.zero (A k)) (hi : LibDPFin.Inner K O A) :
    O.le (K.mul (castN K ((1 + 2) * (m + m + 1 + 2))) (K.mul (Sw K m A 1) (Sw K m A 3)))
      (K.mul (castN K ((1 + 1) * (m + m + 1 + 3))) (K.mul (Sw K m A 2) (Sw K m A 2))) := by
  have h := LibSelfConvAllR1.all_r1 K O m A (h0 0) (h0 1) (hi 0 1 0) (hi 0 1 1) (hi 1 1 0)
  have e1 : castN K (3 * (m + m + 3)) = K.mul (castN K 1) (castN K ((1 + 2) * (m + m + 1 + 2))) := by
    simp only [LibFrob.castN_mul K, LibBinom.castN_add K]; lib_ringz
  have e2 : castN K (4 * (m + 2)) = K.mul (castN K 1) (castN K ((1 + 1) * (m + m + 1 + 3))) := by
    simp only [LibFrob.castN_mul K, LibBinom.castN_add K]; lib_ringz
  rw [e1, e2] at h
  have p := (LibLCHeat.castN_succ_pos K O h10 0)
  exact O.pos_cancel _ _ _ p.1 p.2 (congr_le K O (by lib_ringz) (by lib_ringz) h)

theorem std2 (h10 : K.one ≠ K.zero) (m : Nat) (A : Nat → R) (h0 : ∀ k, O.le K.zero (A k)) (hi : LibDPFin.Inner K O A) :
    O.le (K.mul (castN K ((2 + 2) * (m + m + 2 + 2))) (K.mul (Sw K m A 2) (Sw K m A 4)))
      (K.mul (castN K ((2 + 1) * (m + m + 2 + 3))) (K.mul (Sw K m A 3) (Sw K m A 3))) := by
  have h := LibSelfConvAllR2.all_r2 K O m A h0 hi
  have e1 : castN K (24 * (m + 2)) = K.mul (castN K 3) (castN K ((2 + 2) * (m + m + 2 + 2))) := by
    simp only [LibFrob.castN_mul K, LibBinom.castN_add K]; lib_ringz
  have e2 : castN K (9 * (m + m + 5)) = K.mul (castN K 3) (castN K ((2 + 1) * (m + m + 2 + 3))) := by
    simp only [LibFrob.castN_mul K, LibBinom.castN_add K]; lib_ringz
  rw [e1, e2] at h
  have p := (LibLCHeat.castN_succ_pos K O h10 2)
  exact O.pos_cancel _ _ _ p.1 p.2 (congr_le K O (by lib_ringz) (by lib_ringz) h)

theorem std3 (h10 : K.one ≠ K.zero) (m : Nat) (A : Nat → R) (h0 : ∀ k, O.le K.zero (A k)) (hi : LibDPFin.Inner K O A) :
    O.le (K.mul (castN K ((3 + 2) * (m + m + 3 + 2))) (K.mul (Sw K m A 3) (Sw K m A 5)))
      (K.mul (castN K ((3 + 1) * (m + m + 3 + 3))) (K.mul (Sw K m A 4) (Sw K m A 4))) := by
  have h := LibSelfConvAllR3.all_r K O m A h0 hi
  have e1 : castN K (720 * (m + m + 5)) = K.mul (castN K 144) (castN K ((3 + 2) * (m + m + 3 + 2))) := by
    simp only [LibFrob.castN_mul K, LibBinom.castN_add K]; lib_ringz
  have e2 : castN K (576 * (m + m + 6)) = K.mul (castN K 144) (castN K ((3 + 1) * (m + m + 3 + 3))) := by
    simp only [LibFrob.castN_mul K, LibBinom.castN_add K]; lib_ringz
  rw [e1, e2] at h
  have p := (LibLCHeat.castN_succ_pos K O h10 143)
  exact O.pos_cancel _ _ _ p.1 p.2 (congr_le K O (by lib_ringz) (by lib_ringz) h)

theorem std4 (h10 : K.one ≠ K.zero) (m : Nat) (A : Nat → R) (h0 : ∀ k, O.le K.zero (A k)) (hi : LibDPFin.Inner K O A) :
    O.le (K.mul (castN K ((4 + 2) * (m + m + 4 + 2))) (K.mul (Sw K m A 4) (Sw K m A 6)))
      (K.mul (castN K ((4 + 1) * (m + m + 4 + 3))) (K.mul (Sw K m A 5) (Sw K m A 5))) := by
  have h := LibSelfConvAllR4.all_r K O m A h0 hi
  have e1 : castN K (17280 * (m + m + 6)) = K.mul (castN K 2880) (castN K ((4 + 2) * (m + m + 4 + 2))) := by
    simp only [LibFrob.castN_mul K, LibBinom.castN_add K]; lib_ringz
  have e2 : castN K (14400 * (m + m + 7)) = K.mul (castN K 2880) (castN K ((4 + 1) * (m + m + 4 + 3))) := by
    simp only [LibFrob.castN_mul K, LibBinom.castN_add K]; lib_ringz
  rw [e1, e2] at h
  have p := (LibLCHeat.castN_succ_pos K O h10 2879)
  exact O.pos_cancel _ _ _ p.1 p.2 (congr_le K O (by lib_ringz) (by lib_ringz) h)

theorem std5 (h10 : K.one ≠ K.zero) (m : Nat) (A : Nat → R) (h0 : ∀ k, O.le K.zero (A k)) (hi : LibDPFin.Inner K O A) :
    O.le (K.mul (castN K ((5 + 2) * (m + m + 5 + 2))) (K.mul (Sw K m A 5) (Sw K m A 7)))
      (K.mul (castN K ((5 + 1) * (m + m + 5 + 3))) (K.mul (Sw K m A 6) (Sw K m A 6))) := by
  have h := LibSelfConvAllR5.all_r K O m A h0 hi
  have e1 : castN K (604800 * (m + m + 7)) = K.mul (castN K 86400) (castN K ((5 + 2) * (m + m + 5 + 2))) := by
    simp only [LibFrob.castN_mul K, LibBinom.castN_add K]; lib_ringz
  have e2 : castN K (518400 * (m + m + 8)) = K.mul (castN K 86400) (castN K ((5 + 1) * (m + m + 5 + 3))) := by
    simp only [LibFrob.castN_mul K, LibBinom.castN_add K]; lib_ringz
  rw [e1, e2] at h
  have p := (LibLCHeat.castN_succ_pos K O h10 86399)
  exact O.pos_cancel _ _ _ p.1 p.2 (congr_le K O (by lib_ringz) (by lib_ringz) h)

theorem std6 (h10 : K.one ≠ K.zero) (m : Nat) (A : Nat → R) (h0 : ∀ k, O.le K.zero (A k)) (hi : LibDPFin.Inner K O A) :
    O.le (K.mul (castN K ((6 + 2) * (m + m + 6 + 2))) (K.mul (Sw K m A 6) (Sw K m A 8)))
      (K.mul (castN K ((6 + 1) * (m + m + 6 + 3))) (K.mul (Sw K m A 7) (Sw K m A 7))) := by
  have h := LibSelfConvAllR6.all_r K O m A h0 hi
  have e1 : castN K (29030400 * (m + m + 8)) = K.mul (castN K 3628800) (castN K ((6 + 2) * (m + m + 6 + 2))) := by
    simp only [LibFrob.castN_mul K, LibBinom.castN_add K]; lib_ringz
  have e2 : castN K (25401600 * (m + m + 9)) = K.mul (castN K 3628800) (castN K ((6 + 1) * (m + m + 6 + 3))) := by
    simp only [LibFrob.castN_mul K, LibBinom.castN_add K]; lib_ringz
  rw [e1, e2] at h
  have p := (LibLCHeat.castN_succ_pos K O h10 3628799)
  exact O.pos_cancel _ _ _ p.1 p.2 (congr_le K O (by lib_ringz) (by lib_ringz) h)

theorem std7 (h10 : K.one ≠ K.zero) (m : Nat) (A : Nat → R) (h0 : ∀ k, O.le K.zero (A k)) (hi : LibDPFin.Inner K O A) :
    O.le (K.mul (castN K ((7 + 2) * (m + m + 7 + 2))) (K.mul (Sw K m A 7) (Sw K m A 9)))
      (K.mul (castN K ((7 + 1) * (m + m + 7 + 3))) (K.mul (Sw K m A 8) (Sw K m A 8))) := by
  have h := LibSelfConvAllR7.all_r K O m A h0 hi
  have e1 : castN K (1828915200 * (m + m + 9)) = K.mul (castN K 203212800) (castN K ((7 + 2) * (m + m + 7 + 2))) := by
    simp only [LibFrob.castN_mul K, LibBinom.castN_add K]; lib_ringz
  have e2 : castN K (1625702400 * (m + m + 10)) = K.mul (castN K 203212800) (castN K ((7 + 1) * (m + m + 7 + 3))) := by
    simp only [LibFrob.castN_mul K, LibBinom.castN_add K]; lib_ringz
  rw [e1, e2] at h
  have p := (LibLCHeat.castN_succ_pos K O h10 203212799)
  exact O.pos_cancel _ _ _ p.1 p.2 (congr_le K O (by lib_ringz) (by lib_ringz) h)

theorem std8 (h10 : K.one ≠ K.zero) (m : Nat) (A : Nat → R) (h0 : ∀ k, O.le K.zero (A k)) (hi : LibDPFin.Inner K O A) :
    O.le (K.mul (castN K ((8 + 2) * (m + m + 8 + 2))) (K.mul (Sw K m A 8) (Sw K m A 10)))
      (K.mul (castN K ((8 + 1) * (m + m + 8 + 3))) (K.mul (Sw K m A 9) (Sw K m A 9))) := by
  have h := LibSelfConvAllR8.all_r K O m A h0 hi
  have e1 : castN K (146313216000 * (m + m + 10)) = K.mul (castN K 14631321600) (castN K ((8 + 2) * (m + m + 8 + 2))) := by
    simp only [LibFrob.castN_mul K, LibBinom.castN_add K]; lib_ringz
  have e2 : castN K (131681894400 * (m + m + 11)) = K.mul (castN K 14631321600) (castN K ((8 + 1) * (m + m + 8 + 3))) := by
    simp only [LibFrob.castN_mul K, LibBinom.castN_add K]; lib_ringz
  rw [e1, e2] at h
  have p := (LibLCHeat.castN_succ_pos K O h10 14631321599)
  exact O.pos_cancel _ _ _ p.1 p.2 (congr_le K O (by lib_ringz) (by lib_ringz) h)

theorem std9 (h10 : K.one ≠ K.zero) (m : Nat) (A : Nat → R) (h0 : ∀ k, O.le K.zero (A k)) (hi : LibDPFin.Inner K O A) :
    O.le (K.mul (castN K ((9 + 2) * (m + m + 9 + 2))) (K.mul (Sw K m A 9) (Sw K m A 11)))
      (K.mul (castN K ((9 + 1) * (m + m + 9 + 3))) (K.mul (Sw K m A 10) (Sw K m A 10))) := by
  have h := LibSelfConvAllR9.all_r K O m A h0 hi
  have e1 : castN K (14485008384000 * (m + m + 11)) = K.mul (castN K 1316818944000) (castN K ((9 + 2) * (m + m + 9 + 2))) := by
    simp only [LibFrob.castN_mul K, LibBinom.castN_add K]; lib_ringz
  have e2 : castN K (13168189440000 * (m + m + 12)) = K.mul (castN K 1316818944000) (castN K ((9 + 1) * (m + m + 9 + 3))) := by
    simp only [LibFrob.castN_mul K, LibBinom.castN_add K]; lib_ringz
  rw [e1, e2] at h
  have p := (LibLCHeat.castN_succ_pos K O h10 1316818943999)
  exact O.pos_cancel _ _ _ p.1 p.2 (congr_le K O (by lib_ringz) (by lib_ringz) h)

theorem std10 (h10 : K.one ≠ K.zero) (m : Nat) (A : Nat → R) (h0 : ∀ k, O.le K.zero (A k)) (hi : LibDPFin.Inner K O A) :
    O.le (K.mul (castN K ((10 + 2) * (m + m + 10 + 2))) (K.mul (Sw K m A 10) (Sw K m A 12)))
      (K.mul (castN K ((10 + 1) * (m + m + 10 + 3))) (K.mul (Sw K m A 11) (Sw K m A 11))) := by
  have h := LibSelfConvAllR10.all_r K O m A h0 hi
  have e1 : castN K (1738201006080000 * (m + m + 12)) = K.mul (castN K 144850083840000) (castN K ((10 + 2) * (m + m + 10 + 2))) := by
    simp only [LibFrob.castN_mul K, LibBinom.castN_add K]; lib_ringz
  have e2 : castN K (1593350922240000 * (m + m + 13)) = K.mul (castN K 144850083840000) (castN K ((10 + 1) * (m + m + 10 + 3))) := by
    simp only [LibFrob.castN_mul K, LibBinom.castN_add K]; lib_ringz
  rw [e1, e2] at h
  have p := (LibLCHeat.castN_succ_pos K O h10 144850083839999)
  exact O.pos_cancel _ _ _ p.1 p.2 (congr_le K O (by lib_ringz) (by lib_ringz) h)

theorem std11 (h10 : K.one ≠ K.zero) (m : Nat) (A : Nat → R) (h0 : ∀ k, O.le K.zero (A k)) (hi : LibDPFin.Inner K O A) :
    O.le (K.mul (castN K ((11 + 2) * (m + m + 11 + 2))) (K.mul (Sw K m A 11) (Sw K m A 13)))
      (K.mul (castN K ((11 + 1) * (m + m + 11 + 3))) (K.mul (Sw K m A 12) (Sw K m A 12))) := by
  have h := LibSelfConvAllR11.all_r K O m A h0 hi
  have e1 : castN K (504085244567224320000 * (m + m + 13)) = K.mul (castN K 38775788043632640000) (castN K ((11 + 2) * (m + m + 11 + 2))) := by
    simp only [LibFrob.castN_mul K, LibBinom.castN_add K]; lib_ringz
  have e2 : castN K (465309456523591680000 * (m + m + 14)) = K.mul (castN K 38775788043632640000) (castN K ((11 + 1) * (m + m + 11 + 3))) := by
    simp only [LibFrob.castN_mul K, LibBinom.castN_add K]; lib_ringz
  rw [e1, e2] at h
  have p := (LibLCHeat.castN_succ_pos K O h10 38775788043632639999)
  exact O.pos_cancel _ _ _ p.1 p.2 (congr_le K O (by lib_ringz) (by lib_ringz) h)

theorem std12 (h10 : K.one ≠ K.zero) (m : Nat) (A : Nat → R) (h0 : ∀ k, O.le K.zero (A k)) (hi : LibDPFin.Inner K O A) :
    O.le (K.mul (castN K ((12 + 2) * (m + m + 12 + 2))) (K.mul (Sw K m A 12) (Sw K m A 14)))
      (K.mul (castN K ((12 + 1) * (m + m + 12 + 3))) (K.mul (Sw K m A 13) (Sw K m A 13))) := by
  have h := LibSelfConvAllR12.all_r K O m A h0 hi
  have e1 : castN K (106400762391727964160000 * (m + m + 14)) = K.mul (castN K 7600054456551997440000) (castN K ((12 + 2) * (m + m + 12 + 2))) := by
    simp only [LibFrob.castN_mul K, LibBinom.castN_add K]; lib_ringz
  have e2 : castN K (98800707935175966720000 * (m + m + 15)) = K.mul (castN K 7600054456551997440000) (castN K ((12 + 1) * (m + m + 12 + 3))) := by
    simp only [LibFrob.castN_mul K, LibBinom.castN_add K]; lib_ringz
  rw [e1, e2] at h
  have p := (LibLCHeat.castN_succ_pos K O h10 7600054456551997439999)
  exact O.pos_cancel _ _ _ p.1 p.2 (congr_le K O (by lib_ringz) (by lib_ringz) h)

theorem std13 (h10 : K.one ≠ K.zero) (m : Nat) (A : Nat → R) (h0 : ∀ k, O.le K.zero (A k)) (hi : LibDPFin.Inner K O A) :
    O.le (K.mul (castN K ((13 + 2) * (m + m + 13 + 2))) (K.mul (Sw K m A 13) (Sw K m A 15)))
      (K.mul (castN K ((13 + 1) * (m + m + 13 + 3))) (K.mul (Sw K m A 14) (Sw K m A 14))) := by
  have h := LibSelfConvAllR13.all_r K O m A h0 hi
  have e1 : castN K (25650183790862991360000000 * (m + m + 15)) = K.mul (castN K 1710012252724199424000000) (castN K ((13 + 2) * (m + m + 13 + 2))) := by
    simp only [LibFrob.castN_mul K, LibBinom.castN_add K]; lib_ringz
  have e2 : castN K (23940171538138791936000000 * (m + m + 16)) = K.mul (castN K 1710012252724199424000000) (castN K ((13 + 1) * (m + m + 13 + 3))) := by
    simp only [LibFrob.castN_mul K, LibBinom.castN_add K]; lib_ringz
  rw [e1, e2] at h
  have p := (LibLCHeat.castN_succ_pos K O h10 1710012252724199423999999)
  exact O.pos_cancel _ _ _ p.1 p.2 (congr_le K O (by lib_ringz) (by lib_ringz) h)

theorem std14 (h10 : K.one ≠ K.zero) (m : Nat) (A : Nat → R) (h0 : ∀ k, O.le K.zero (A k)) (hi : LibDPFin.Inner K O A) :
    O.le (K.mul (castN K ((14 + 2) * (m + m + 14 + 2))) (K.mul (Sw K m A 14) (Sw K m A 16)))
      (K.mul (castN K ((14 + 1) * (m + m + 14 + 3))) (K.mul (Sw K m A 15) (Sw K m A 15))) := by
  have h := LibSelfConvAllR14.all_r K O m A h0 hi
  have e1 : castN K (7004210187158320840704000000 * (m + m + 16)) = K.mul (castN K 437763136697395052544000000) (castN K ((14 + 2) * (m + m + 14 + 2))) := by
    simp only [LibFrob.castN_mul K, LibBinom.castN_add K]; lib_ringz
  have e2 : castN K (6566447050460925788160000000 * (m + m + 17)) = K.mul (castN K 437763136697395052544000000) (castN K ((14 + 1) * (m + m + 14 + 3))) := by
    simp only [LibFrob.castN_mul K, LibBinom.castN_add K]; lib_ringz
  rw [e1, e2] at h
  have p := (LibLCHeat.castN_succ_pos K O h10 437763136697395052543999999)
  exact O.pos_cancel _ _ _ p.1 p.2 (congr_le K O (by lib_ringz) (by lib_ringz) h)

theorem std15 (h10 : K.one ≠ K.zero) (m : Nat) (A : Nat → R) (h0 : ∀ k, O.le K.zero (A k)) (hi : LibDPFin.Inner K O A) :
    O.le (K.mul (castN K ((15 + 2) * (m + m + 15 + 2))) (K.mul (Sw K m A 15) (Sw K m A 17)))
      (K.mul (castN K ((15 + 1) * (m + m + 15 + 3))) (K.mul (Sw K m A 16) (Sw K m A 16))) := by
  have h := LibSelfConvAllR15.all_r K O m A h0 hi
  have e1 : castN K (2150730290594301893148672000000 * (m + m + 17)) = K.mul (castN K 126513546505547170185216000000) (castN K ((15 + 2) * (m + m + 15 + 2))) := by
    simp only [LibFrob.castN_mul K, LibBinom.castN_add K]; lib_ringz
  have e2 : castN K (2024216744088754722963456000000 * (m + m + 18)) = K.mul (castN K 126513546505547170185216000000) (castN K ((15 + 1) * (m + m + 15 + 3))) := by
    simp only [LibFrob.castN_mul K, LibBinom.castN_add K]; lib_ringz
  rw [e1, e2] at h
  have p := (LibLCHeat.castN_succ_pos K O h10 126513546505547170185215999999)
  exact O.pos_cancel _ _ _ p.1 p.2 (congr_le K O (by lib_ringz) (by lib_ringz) h)

/-- every weight r = m+1 and every n <= 15: S_n / C(n+2m+1, n) is log-concave. -/
theorem upto (h10 : K.one ≠ K.zero) (m n : Nat) (hn : n ≤ 15) (A : Nat → R) (h0 : ∀ k, O.le K.zero (A k))
    (hi : LibDPFin.Inner K O A) :
    O.le (K.mul (castN K ((n + 2) * (m + m + n + 2))) (K.mul (Sw K m A n) (Sw K m A (n + 2))))
      (K.mul (castN K ((n + 1) * (m + m + n + 3))) (K.mul (Sw K m A (n + 1)) (Sw K m A (n + 1)))) :=
  match n, hn with
  | 0, _ => std0 K O h10 m A h0 hi
  | 1, _ => std1 K O h10 m A h0 hi
  | 2, _ => std2 K O h10 m A h0 hi
  | 3, _ => std3 K O h10 m A h0 hi
  | 4, _ => std4 K O h10 m A h0 hi
  | 5, _ => std5 K O h10 m A h0 hi
  | 6, _ => std6 K O h10 m A h0 hi
  | 7, _ => std7 K O h10 m A h0 hi
  | 8, _ => std8 K O h10 m A h0 hi
  | 9, _ => std9 K O h10 m A h0 hi
  | 10, _ => std10 K O h10 m A h0 hi
  | 11, _ => std11 K O h10 m A h0 hi
  | 12, _ => std12 K O h10 m A h0 hi
  | 13, _ => std13 K O h10 m A h0 hi
  | 14, _ => std14 K O h10 m A h0 hi
  | 15, _ => std15 K O h10 m A h0 hi
  | k + 16, h => absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h))))))))))))))) (Nat.not_succ_le_zero k)

end LibSelfConvAllUpto15

#print axioms LibSelfConvAllUpto15.std0
#print axioms LibSelfConvAllUpto15.std1
#print axioms LibSelfConvAllUpto15.std2
#print axioms LibSelfConvAllUpto15.std3
#print axioms LibSelfConvAllUpto15.std4
#print axioms LibSelfConvAllUpto15.std5
#print axioms LibSelfConvAllUpto15.std6
#print axioms LibSelfConvAllUpto15.std7
#print axioms LibSelfConvAllUpto15.std8
#print axioms LibSelfConvAllUpto15.std9
#print axioms LibSelfConvAllUpto15.std10
#print axioms LibSelfConvAllUpto15.std11
#print axioms LibSelfConvAllUpto15.std12
#print axioms LibSelfConvAllUpto15.std13
#print axioms LibSelfConvAllUpto15.std14
#print axioms LibSelfConvAllUpto15.std15
#print axioms LibSelfConvAllUpto15.upto
