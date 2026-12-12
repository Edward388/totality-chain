/-
  ym/BondLCL14 — T45, G54: (A) for v-good lists of length 14 at every index n:
    (n+2)² c_n c_{n+2} ≤ (n+1)(n+3) c_{n+1}²  for c = X·X.
  n ≤ 7: BondLC7 (every length); 8 ≤ n ≤ 25: LCL14n<n>.prod_lc<n> (kernel-checked D·D certificates, common
  denominators cancelled by BondLC3.scale_cancel); n ≥ 26: BondLCBig (both sides vanish). Lean 4 core only, no axioms.
-/
import ym.BondLC7
import ym.BondLC3
import ym.BondLCBig
import ym.RingZ
import ym.LCL14n8
import ym.LCL14n9
import ym.LCL14n10
import ym.LCL14n11
import ym.LCL14n12
import ym.LCL14n13
import ym.LCL14n14
import ym.LCL14n15
import ym.LCL14n16
import ym.LCL14n17
import ym.LCL14n18
import ym.LCL14n19
import ym.LCL14n20
import ym.LCL14n21
import ym.LCL14n22
import ym.LCL14n23
import ym.LCL14n24
import ym.LCL14n25

set_option maxHeartbeats 0

namespace BondLCL14

open YMChain SU2Char HeatPair MigdalCone LinkIntegral

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def Stmt (X : List R) (n : Nat) : Prop :=
  O.le (K.mul (LibRing.castN K ((n + 2) * (n + 2))) (K.mul (cgc K X X n) (cgc K X X (n + 2))))
    (K.mul (LibRing.castN K ((n + 1) * (n + 3))) (K.mul (cgc K X X (n + 1)) (cgc K X X (n + 1))))

theorem up7 (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (X : List R) (hXg : L1Full.Good K O X) (hX : X.length = 14) (n : Nat) (hn : n ≤ 7) : Stmt K O X n :=
  BondLC7.bond_lc_le7 K O F h1 h10 X hXg 12 hX n hn

theorem up8 (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (X : List R) (hXg : L1Full.Good K O X) (hX : X.length = 14) (n : Nat) (hn : n ≤ 8) : Stmt K O X n := by
  cases Nat.lt_or_ge n 8 with
  | inl h => exact up7 K O F h1 h10 X hXg hX n (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 8 := Nat.le_antisymm hn h
    subst e
    have g := LCL14.prod_lc8 K O F X hXg hX
    apply BondLC3.scale_cancel K O h1 h10 455
    have e1 : K.mul (LibRing.castN K (455 + 1)) (K.mul (LibRing.castN K ((8 + 2) * (8 + 2)))
        (K.mul (cgc K X X 8) (cgc K X X (8 + 2))))
        = K.mul (LibRing.castN K 45600) (K.mul (cgc K X X 8) (cgc K X X 10)) :=
      (K.mul_assoc _ _ _).symm.trans (congrArg (fun t => K.mul t (K.mul (cgc K X X 8) (cgc K X X (8 + 2))))
        (RingZ.castN_mul K _ _).symm)
    have e2 : K.mul (LibRing.castN K (455 + 1)) (K.mul (LibRing.castN K ((8 + 1) * (8 + 3)))
        (K.mul (cgc K X X (8 + 1)) (cgc K X X (8 + 1))))
        = K.mul (LibRing.castN K 45144) (K.mul (cgc K X X 9) (cgc K X X 9)) :=
      (K.mul_assoc _ _ _).symm.trans (congrArg (fun t => K.mul t (K.mul (cgc K X X (8 + 1)) (cgc K X X (8 + 1))))
        (RingZ.castN_mul K _ _).symm)
    rw [e1, e2]
    exact g

theorem up9 (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (X : List R) (hXg : L1Full.Good K O X) (hX : X.length = 14) (n : Nat) (hn : n ≤ 9) : Stmt K O X n := by
  cases Nat.lt_or_ge n 9 with
  | inl h => exact up8 K O F h1 h10 X hXg hX n (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 9 := Nat.le_antisymm hn h
    subst e
    have g := LCL14.prod_lc9 K O F X hXg hX
    apply BondLC3.scale_cancel K O h1 h10 2134
    have e1 : K.mul (LibRing.castN K (2134 + 1)) (K.mul (LibRing.castN K ((9 + 2) * (9 + 2)))
        (K.mul (cgc K X X 9) (cgc K X X (9 + 2))))
        = K.mul (LibRing.castN K 258335) (K.mul (cgc K X X 9) (cgc K X X 11)) :=
      (K.mul_assoc _ _ _).symm.trans (congrArg (fun t => K.mul t (K.mul (cgc K X X 9) (cgc K X X (9 + 2))))
        (RingZ.castN_mul K _ _).symm)
    have e2 : K.mul (LibRing.castN K (2134 + 1)) (K.mul (LibRing.castN K ((9 + 1) * (9 + 3)))
        (K.mul (cgc K X X (9 + 1)) (cgc K X X (9 + 1))))
        = K.mul (LibRing.castN K 256200) (K.mul (cgc K X X 10) (cgc K X X 10)) :=
      (K.mul_assoc _ _ _).symm.trans (congrArg (fun t => K.mul t (K.mul (cgc K X X (9 + 1)) (cgc K X X (9 + 1))))
        (RingZ.castN_mul K _ _).symm)
    rw [e1, e2]
    exact g

theorem up10 (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (X : List R) (hXg : L1Full.Good K O X) (hX : X.length = 14) (n : Nat) (hn : n ≤ 10) : Stmt K O X n := by
  cases Nat.lt_or_ge n 10 with
  | inl h => exact up9 K O F h1 h10 X hXg hX n (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 10 := Nat.le_antisymm hn h
    subst e
    have g := LCL14.prod_lc10 K O F X hXg hX
    apply BondLC3.scale_cancel K O h1 h10 109927
    have e1 : K.mul (LibRing.castN K (109927 + 1)) (K.mul (LibRing.castN K ((10 + 2) * (10 + 2)))
        (K.mul (cgc K X X 10) (cgc K X X (10 + 2))))
        = K.mul (LibRing.castN K 15829632) (K.mul (cgc K X X 10) (cgc K X X 12)) :=
      (K.mul_assoc _ _ _).symm.trans (congrArg (fun t => K.mul t (K.mul (cgc K X X 10) (cgc K X X (10 + 2))))
        (RingZ.castN_mul K _ _).symm)
    have e2 : K.mul (LibRing.castN K (109927 + 1)) (K.mul (LibRing.castN K ((10 + 1) * (10 + 3)))
        (K.mul (cgc K X X (10 + 1)) (cgc K X X (10 + 1))))
        = K.mul (LibRing.castN K 15719704) (K.mul (cgc K X X 11) (cgc K X X 11)) :=
      (K.mul_assoc _ _ _).symm.trans (congrArg (fun t => K.mul t (K.mul (cgc K X X (10 + 1)) (cgc K X X (10 + 1))))
        (RingZ.castN_mul K _ _).symm)
    rw [e1, e2]
    exact g

theorem up11 (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (X : List R) (hXg : L1Full.Good K O X) (hX : X.length = 14) (n : Nat) (hn : n ≤ 11) : Stmt K O X n := by
  cases Nat.lt_or_ge n 11 with
  | inl h => exact up10 K O F h1 h10 X hXg hX n (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 11 := Nat.le_antisymm hn h
    subst e
    have g := LCL14.prod_lc11 K O F X hXg hX
    apply BondLC3.scale_cancel K O h1 h10 483
    have e1 : K.mul (LibRing.castN K (483 + 1)) (K.mul (LibRing.castN K ((11 + 2) * (11 + 2)))
        (K.mul (cgc K X X 11) (cgc K X X (11 + 2))))
        = K.mul (LibRing.castN K 81796) (K.mul (cgc K X X 11) (cgc K X X 13)) :=
      (K.mul_assoc _ _ _).symm.trans (congrArg (fun t => K.mul t (K.mul (cgc K X X 11) (cgc K X X (11 + 2))))
        (RingZ.castN_mul K _ _).symm)
    have e2 : K.mul (LibRing.castN K (483 + 1)) (K.mul (LibRing.castN K ((11 + 1) * (11 + 3)))
        (K.mul (cgc K X X (11 + 1)) (cgc K X X (11 + 1))))
        = K.mul (LibRing.castN K 81312) (K.mul (cgc K X X 12) (cgc K X X 12)) :=
      (K.mul_assoc _ _ _).symm.trans (congrArg (fun t => K.mul t (K.mul (cgc K X X (11 + 1)) (cgc K X X (11 + 1))))
        (RingZ.castN_mul K _ _).symm)
    rw [e1, e2]
    exact g

theorem up12 (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (X : List R) (hXg : L1Full.Good K O X) (hX : X.length = 14) (n : Nat) (hn : n ≤ 12) : Stmt K O X n := by
  cases Nat.lt_or_ge n 12 with
  | inl h => exact up11 K O F h1 h10 X hXg hX n (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 12 := Nat.le_antisymm hn h
    subst e
    have g := LCL14.prod_lc12 K O F X hXg hX
    apply BondLC3.scale_cancel K O h1 h10 2
    have e1 : K.mul (LibRing.castN K (2 + 1)) (K.mul (LibRing.castN K ((12 + 2) * (12 + 2)))
        (K.mul (cgc K X X 12) (cgc K X X (12 + 2))))
        = K.mul (LibRing.castN K 588) (K.mul (cgc K X X 12) (cgc K X X 14)) :=
      (K.mul_assoc _ _ _).symm.trans (congrArg (fun t => K.mul t (K.mul (cgc K X X 12) (cgc K X X (12 + 2))))
        (RingZ.castN_mul K _ _).symm)
    have e2 : K.mul (LibRing.castN K (2 + 1)) (K.mul (LibRing.castN K ((12 + 1) * (12 + 3)))
        (K.mul (cgc K X X (12 + 1)) (cgc K X X (12 + 1))))
        = K.mul (LibRing.castN K 585) (K.mul (cgc K X X 13) (cgc K X X 13)) :=
      (K.mul_assoc _ _ _).symm.trans (congrArg (fun t => K.mul t (K.mul (cgc K X X (12 + 1)) (cgc K X X (12 + 1))))
        (RingZ.castN_mul K _ _).symm)
    rw [e1, e2]
    exact g

theorem up13 (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (X : List R) (hXg : L1Full.Good K O X) (hX : X.length = 14) (n : Nat) (hn : n ≤ 13) : Stmt K O X n := by
  cases Nat.lt_or_ge n 13 with
  | inl h => exact up12 K O F h1 h10 X hXg hX n (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 13 := Nat.le_antisymm hn h
    subst e
    have g := LCL14.prod_lc13 K O F X hXg hX
    apply BondLC3.scale_cancel K O h1 h10 221
    have e1 : K.mul (LibRing.castN K (221 + 1)) (K.mul (LibRing.castN K ((13 + 2) * (13 + 2)))
        (K.mul (cgc K X X 13) (cgc K X X (13 + 2))))
        = K.mul (LibRing.castN K 49950) (K.mul (cgc K X X 13) (cgc K X X 15)) :=
      (K.mul_assoc _ _ _).symm.trans (congrArg (fun t => K.mul t (K.mul (cgc K X X 13) (cgc K X X (13 + 2))))
        (RingZ.castN_mul K _ _).symm)
    have e2 : K.mul (LibRing.castN K (221 + 1)) (K.mul (LibRing.castN K ((13 + 1) * (13 + 3)))
        (K.mul (cgc K X X (13 + 1)) (cgc K X X (13 + 1))))
        = K.mul (LibRing.castN K 49728) (K.mul (cgc K X X 14) (cgc K X X 14)) :=
      (K.mul_assoc _ _ _).symm.trans (congrArg (fun t => K.mul t (K.mul (cgc K X X (13 + 1)) (cgc K X X (13 + 1))))
        (RingZ.castN_mul K _ _).symm)
    rw [e1, e2]
    exact g

theorem up14 (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (X : List R) (hXg : L1Full.Good K O X) (hX : X.length = 14) (n : Nat) (hn : n ≤ 14) : Stmt K O X n := by
  cases Nat.lt_or_ge n 14 with
  | inl h => exact up13 K O F h1 h10 X hXg hX n (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 14 := Nat.le_antisymm hn h
    subst e
    have g := LCL14.prod_lc14 K O F X hXg hX
    apply BondLC3.scale_cancel K O h1 h10 4
    have e1 : K.mul (LibRing.castN K (4 + 1)) (K.mul (LibRing.castN K ((14 + 2) * (14 + 2)))
        (K.mul (cgc K X X 14) (cgc K X X (14 + 2))))
        = K.mul (LibRing.castN K 1280) (K.mul (cgc K X X 14) (cgc K X X 16)) :=
      (K.mul_assoc _ _ _).symm.trans (congrArg (fun t => K.mul t (K.mul (cgc K X X 14) (cgc K X X (14 + 2))))
        (RingZ.castN_mul K _ _).symm)
    have e2 : K.mul (LibRing.castN K (4 + 1)) (K.mul (LibRing.castN K ((14 + 1) * (14 + 3)))
        (K.mul (cgc K X X (14 + 1)) (cgc K X X (14 + 1))))
        = K.mul (LibRing.castN K 1275) (K.mul (cgc K X X 15) (cgc K X X 15)) :=
      (K.mul_assoc _ _ _).symm.trans (congrArg (fun t => K.mul t (K.mul (cgc K X X (14 + 1)) (cgc K X X (14 + 1))))
        (RingZ.castN_mul K _ _).symm)
    rw [e1, e2]
    exact g

theorem up15 (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (X : List R) (hXg : L1Full.Good K O X) (hX : X.length = 14) (n : Nat) (hn : n ≤ 15) : Stmt K O X n := by
  cases Nat.lt_or_ge n 15 with
  | inl h => exact up14 K O F h1 h10 X hXg hX n (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 15 := Nat.le_antisymm hn h
    subst e
    exact LCL14.prod_lc15 K O F X hXg hX

theorem up16 (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (X : List R) (hXg : L1Full.Good K O X) (hX : X.length = 14) (n : Nat) (hn : n ≤ 16) : Stmt K O X n := by
  cases Nat.lt_or_ge n 16 with
  | inl h => exact up15 K O F h1 h10 X hXg hX n (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 16 := Nat.le_antisymm hn h
    subst e
    exact LCL14.prod_lc16 K O F X hXg hX

theorem up17 (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (X : List R) (hXg : L1Full.Good K O X) (hX : X.length = 14) (n : Nat) (hn : n ≤ 17) : Stmt K O X n := by
  cases Nat.lt_or_ge n 17 with
  | inl h => exact up16 K O F h1 h10 X hXg hX n (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 17 := Nat.le_antisymm hn h
    subst e
    have g := LCL14.prod_lc17 K O F X hXg hX
    apply BondLC3.scale_cancel K O h1 h10 2
    have e1 : K.mul (LibRing.castN K (2 + 1)) (K.mul (LibRing.castN K ((17 + 2) * (17 + 2)))
        (K.mul (cgc K X X 17) (cgc K X X (17 + 2))))
        = K.mul (LibRing.castN K 1083) (K.mul (cgc K X X 17) (cgc K X X 19)) :=
      (K.mul_assoc _ _ _).symm.trans (congrArg (fun t => K.mul t (K.mul (cgc K X X 17) (cgc K X X (17 + 2))))
        (RingZ.castN_mul K _ _).symm)
    have e2 : K.mul (LibRing.castN K (2 + 1)) (K.mul (LibRing.castN K ((17 + 1) * (17 + 3)))
        (K.mul (cgc K X X (17 + 1)) (cgc K X X (17 + 1))))
        = K.mul (LibRing.castN K 1080) (K.mul (cgc K X X 18) (cgc K X X 18)) :=
      (K.mul_assoc _ _ _).symm.trans (congrArg (fun t => K.mul t (K.mul (cgc K X X (17 + 1)) (cgc K X X (17 + 1))))
        (RingZ.castN_mul K _ _).symm)
    rw [e1, e2]
    exact g

theorem up18 (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (X : List R) (hXg : L1Full.Good K O X) (hX : X.length = 14) (n : Nat) (hn : n ≤ 18) : Stmt K O X n := by
  cases Nat.lt_or_ge n 18 with
  | inl h => exact up17 K O F h1 h10 X hXg hX n (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 18 := Nat.le_antisymm hn h
    subst e
    exact LCL14.prod_lc18 K O F X hXg hX

theorem up19 (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (X : List R) (hXg : L1Full.Good K O X) (hX : X.length = 14) (n : Nat) (hn : n ≤ 19) : Stmt K O X n := by
  cases Nat.lt_or_ge n 19 with
  | inl h => exact up18 K O F h1 h10 X hXg hX n (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 19 := Nat.le_antisymm hn h
    subst e
    exact LCL14.prod_lc19 K O F X hXg hX

theorem up20 (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (X : List R) (hXg : L1Full.Good K O X) (hX : X.length = 14) (n : Nat) (hn : n ≤ 20) : Stmt K O X n := by
  cases Nat.lt_or_ge n 20 with
  | inl h => exact up19 K O F h1 h10 X hXg hX n (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 20 := Nat.le_antisymm hn h
    subst e
    exact LCL14.prod_lc20 K O F X hXg hX

theorem up21 (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (X : List R) (hXg : L1Full.Good K O X) (hX : X.length = 14) (n : Nat) (hn : n ≤ 21) : Stmt K O X n := by
  cases Nat.lt_or_ge n 21 with
  | inl h => exact up20 K O F h1 h10 X hXg hX n (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 21 := Nat.le_antisymm hn h
    subst e
    exact LCL14.prod_lc21 K O F X hXg hX

theorem up22 (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (X : List R) (hXg : L1Full.Good K O X) (hX : X.length = 14) (n : Nat) (hn : n ≤ 22) : Stmt K O X n := by
  cases Nat.lt_or_ge n 22 with
  | inl h => exact up21 K O F h1 h10 X hXg hX n (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 22 := Nat.le_antisymm hn h
    subst e
    exact LCL14.prod_lc22 K O F X hXg hX

theorem up23 (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (X : List R) (hXg : L1Full.Good K O X) (hX : X.length = 14) (n : Nat) (hn : n ≤ 23) : Stmt K O X n := by
  cases Nat.lt_or_ge n 23 with
  | inl h => exact up22 K O F h1 h10 X hXg hX n (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 23 := Nat.le_antisymm hn h
    subst e
    exact LCL14.prod_lc23 K O F X hXg hX

theorem up24 (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (X : List R) (hXg : L1Full.Good K O X) (hX : X.length = 14) (n : Nat) (hn : n ≤ 24) : Stmt K O X n := by
  cases Nat.lt_or_ge n 24 with
  | inl h => exact up23 K O F h1 h10 X hXg hX n (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 24 := Nat.le_antisymm hn h
    subst e
    exact LCL14.prod_lc24 K O F X hXg hX

theorem up25 (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (X : List R) (hXg : L1Full.Good K O X) (hX : X.length = 14) (n : Nat) (hn : n ≤ 25) : Stmt K O X n := by
  cases Nat.lt_or_ge n 25 with
  | inl h => exact up24 K O F h1 h10 X hXg hX n (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 25 := Nat.le_antisymm hn h
    subst e
    exact LCL14.prod_lc25 K O F X hXg hX

/-- **(A) for every v-good list of length 14, at every index** -/
theorem bond_lc_len14 (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (X : List R) (hXg : L1Full.Good K O X) (hX : X.length = 14) (n : Nat) : Stmt K O X n := by
  cases Nat.lt_or_ge n 26 with
  | inl h => exact up25 K O F h1 h10 X hXg hX n (Nat.le_of_lt_succ h)
  | inr h =>
    apply BondLCBig.bond_lc_big K O h1 X n
    rw [hX]
    exact Nat.le_trans (by decide : 14 + 14 ≤ 26 + 2 + 1) (Nat.add_le_add_right (Nat.add_le_add_right h 2) 1)

end BondLCL14

#print axioms BondLCL14.up7
#print axioms BondLCL14.up8
#print axioms BondLCL14.up9
#print axioms BondLCL14.up10
#print axioms BondLCL14.up11
#print axioms BondLCL14.up12
#print axioms BondLCL14.up13
#print axioms BondLCL14.up14
#print axioms BondLCL14.up15
#print axioms BondLCL14.up16
#print axioms BondLCL14.up17
#print axioms BondLCL14.up18
#print axioms BondLCL14.up19
#print axioms BondLCL14.up20
#print axioms BondLCL14.up21
#print axioms BondLCL14.up22
#print axioms BondLCL14.up23
#print axioms BondLCL14.up24
#print axioms BondLCL14.up25
#print axioms BondLCL14.bond_lc_len14
