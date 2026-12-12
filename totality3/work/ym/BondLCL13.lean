/-
  ym/BondLCL13 — T45, G54: (A) for v-good lists of length 13 at every index n:
    (n+2)² c_n c_{n+2} ≤ (n+1)(n+3) c_{n+1}²  for c = X·X.
  n ≤ 6: BondLC6 (every length); 7 ≤ n ≤ 23: LCL13n<n>.prod_lc<n> (kernel-checked D·D certificates, common
  denominators cancelled by BondLC3.scale_cancel); n ≥ 24: BondLCBig (both sides vanish). Lean 4 core only, no axioms.
-/
import ym.BondLC6
import ym.BondLC3
import ym.BondLCBig
import ym.RingZ
import ym.LCL13n7
import ym.LCL13n8
import ym.LCL13n9
import ym.LCL13n10
import ym.LCL13n11
import ym.LCL13n12
import ym.LCL13n13
import ym.LCL13n14
import ym.LCL13n15
import ym.LCL13n16
import ym.LCL13n17
import ym.LCL13n18
import ym.LCL13n19
import ym.LCL13n20
import ym.LCL13n21
import ym.LCL13n22
import ym.LCL13n23

set_option maxHeartbeats 0

namespace BondLCL13

open YMChain SU2Char HeatPair MigdalCone LinkIntegral

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def Stmt (X : List R) (n : Nat) : Prop :=
  O.le (K.mul (LibRing.castN K ((n + 2) * (n + 2))) (K.mul (cgc K X X n) (cgc K X X (n + 2))))
    (K.mul (LibRing.castN K ((n + 1) * (n + 3))) (K.mul (cgc K X X (n + 1)) (cgc K X X (n + 1))))

theorem up6 (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (X : List R) (hXg : L1Full.Good K O X) (hX : X.length = 13) (n : Nat) (hn : n ≤ 6) : Stmt K O X n :=
  BondLC6.bond_lc_le6 K O F h1 h10 X hXg 11 hX n hn

theorem up7 (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (X : List R) (hXg : L1Full.Good K O X) (hX : X.length = 13) (n : Nat) (hn : n ≤ 7) : Stmt K O X n := by
  cases Nat.lt_or_ge n 7 with
  | inl h => exact up6 K O F h1 h10 X hXg hX n (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 7 := Nat.le_antisymm hn h
    subst e
    have g := LCL13.prod_lc7 K O F X hXg hX
    apply BondLC3.scale_cancel K O h1 h10 233
    have e1 : K.mul (LibRing.castN K (233 + 1)) (K.mul (LibRing.castN K ((7 + 2) * (7 + 2)))
        (K.mul (cgc K X X 7) (cgc K X X (7 + 2))))
        = K.mul (LibRing.castN K 18954) (K.mul (cgc K X X 7) (cgc K X X 9)) :=
      (K.mul_assoc _ _ _).symm.trans (congrArg (fun t => K.mul t (K.mul (cgc K X X 7) (cgc K X X (7 + 2))))
        (RingZ.castN_mul K _ _).symm)
    have e2 : K.mul (LibRing.castN K (233 + 1)) (K.mul (LibRing.castN K ((7 + 1) * (7 + 3)))
        (K.mul (cgc K X X (7 + 1)) (cgc K X X (7 + 1))))
        = K.mul (LibRing.castN K 18720) (K.mul (cgc K X X 8) (cgc K X X 8)) :=
      (K.mul_assoc _ _ _).symm.trans (congrArg (fun t => K.mul t (K.mul (cgc K X X (7 + 1)) (cgc K X X (7 + 1))))
        (RingZ.castN_mul K _ _).symm)
    rw [e1, e2]
    exact g

theorem up8 (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (X : List R) (hXg : L1Full.Good K O X) (hX : X.length = 13) (n : Nat) (hn : n ≤ 8) : Stmt K O X n := by
  cases Nat.lt_or_ge n 8 with
  | inl h => exact up7 K O F h1 h10 X hXg hX n (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 8 := Nat.le_antisymm hn h
    subst e
    have g := LCL13.prod_lc8 K O F X hXg hX
    apply BondLC3.scale_cancel K O h1 h10 2584
    have e1 : K.mul (LibRing.castN K (2584 + 1)) (K.mul (LibRing.castN K ((8 + 2) * (8 + 2)))
        (K.mul (cgc K X X 8) (cgc K X X (8 + 2))))
        = K.mul (LibRing.castN K 258500) (K.mul (cgc K X X 8) (cgc K X X 10)) :=
      (K.mul_assoc _ _ _).symm.trans (congrArg (fun t => K.mul t (K.mul (cgc K X X 8) (cgc K X X (8 + 2))))
        (RingZ.castN_mul K _ _).symm)
    have e2 : K.mul (LibRing.castN K (2584 + 1)) (K.mul (LibRing.castN K ((8 + 1) * (8 + 3)))
        (K.mul (cgc K X X (8 + 1)) (cgc K X X (8 + 1))))
        = K.mul (LibRing.castN K 255915) (K.mul (cgc K X X 9) (cgc K X X 9)) :=
      (K.mul_assoc _ _ _).symm.trans (congrArg (fun t => K.mul t (K.mul (cgc K X X (8 + 1)) (cgc K X X (8 + 1))))
        (RingZ.castN_mul K _ _).symm)
    rw [e1, e2]
    exact g

theorem up9 (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (X : List R) (hXg : L1Full.Good K O X) (hX : X.length = 13) (n : Nat) (hn : n ≤ 9) : Stmt K O X n := by
  cases Nat.lt_or_ge n 9 with
  | inl h => exact up8 K O F h1 h10 X hXg hX n (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 9 := Nat.le_antisymm hn h
    subst e
    have g := LCL13.prod_lc9 K O F X hXg hX
    apply BondLC3.scale_cancel K O h1 h10 24
    have e1 : K.mul (LibRing.castN K (24 + 1)) (K.mul (LibRing.castN K ((9 + 2) * (9 + 2)))
        (K.mul (cgc K X X 9) (cgc K X X (9 + 2))))
        = K.mul (LibRing.castN K 3025) (K.mul (cgc K X X 9) (cgc K X X 11)) :=
      (K.mul_assoc _ _ _).symm.trans (congrArg (fun t => K.mul t (K.mul (cgc K X X 9) (cgc K X X (9 + 2))))
        (RingZ.castN_mul K _ _).symm)
    have e2 : K.mul (LibRing.castN K (24 + 1)) (K.mul (LibRing.castN K ((9 + 1) * (9 + 3)))
        (K.mul (cgc K X X (9 + 1)) (cgc K X X (9 + 1))))
        = K.mul (LibRing.castN K 3000) (K.mul (cgc K X X 10) (cgc K X X 10)) :=
      (K.mul_assoc _ _ _).symm.trans (congrArg (fun t => K.mul t (K.mul (cgc K X X (9 + 1)) (cgc K X X (9 + 1))))
        (RingZ.castN_mul K _ _).symm)
    rw [e1, e2]
    exact g

theorem up10 (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (X : List R) (hXg : L1Full.Good K O X) (hX : X.length = 13) (n : Nat) (hn : n ≤ 10) : Stmt K O X n := by
  cases Nat.lt_or_ge n 10 with
  | inl h => exact up9 K O F h1 h10 X hXg hX n (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 10 := Nat.le_antisymm hn h
    subst e
    have g := LCL13.prod_lc10 K O F X hXg hX
    apply BondLC3.scale_cancel K O h1 h10 3
    have e1 : K.mul (LibRing.castN K (3 + 1)) (K.mul (LibRing.castN K ((10 + 2) * (10 + 2)))
        (K.mul (cgc K X X 10) (cgc K X X (10 + 2))))
        = K.mul (LibRing.castN K 576) (K.mul (cgc K X X 10) (cgc K X X 12)) :=
      (K.mul_assoc _ _ _).symm.trans (congrArg (fun t => K.mul t (K.mul (cgc K X X 10) (cgc K X X (10 + 2))))
        (RingZ.castN_mul K _ _).symm)
    have e2 : K.mul (LibRing.castN K (3 + 1)) (K.mul (LibRing.castN K ((10 + 1) * (10 + 3)))
        (K.mul (cgc K X X (10 + 1)) (cgc K X X (10 + 1))))
        = K.mul (LibRing.castN K 572) (K.mul (cgc K X X 11) (cgc K X X 11)) :=
      (K.mul_assoc _ _ _).symm.trans (congrArg (fun t => K.mul t (K.mul (cgc K X X (10 + 1)) (cgc K X X (10 + 1))))
        (RingZ.castN_mul K _ _).symm)
    rw [e1, e2]
    exact g

theorem up11 (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (X : List R) (hXg : L1Full.Good K O X) (hX : X.length = 13) (n : Nat) (hn : n ≤ 11) : Stmt K O X n := by
  cases Nat.lt_or_ge n 11 with
  | inl h => exact up10 K O F h1 h10 X hXg hX n (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 11 := Nat.le_antisymm hn h
    subst e
    have g := LCL13.prod_lc11 K O F X hXg hX
    apply BondLC3.scale_cancel K O h1 h10 18
    have e1 : K.mul (LibRing.castN K (18 + 1)) (K.mul (LibRing.castN K ((11 + 2) * (11 + 2)))
        (K.mul (cgc K X X 11) (cgc K X X (11 + 2))))
        = K.mul (LibRing.castN K 3211) (K.mul (cgc K X X 11) (cgc K X X 13)) :=
      (K.mul_assoc _ _ _).symm.trans (congrArg (fun t => K.mul t (K.mul (cgc K X X 11) (cgc K X X (11 + 2))))
        (RingZ.castN_mul K _ _).symm)
    have e2 : K.mul (LibRing.castN K (18 + 1)) (K.mul (LibRing.castN K ((11 + 1) * (11 + 3)))
        (K.mul (cgc K X X (11 + 1)) (cgc K X X (11 + 1))))
        = K.mul (LibRing.castN K 3192) (K.mul (cgc K X X 12) (cgc K X X 12)) :=
      (K.mul_assoc _ _ _).symm.trans (congrArg (fun t => K.mul t (K.mul (cgc K X X (11 + 1)) (cgc K X X (11 + 1))))
        (RingZ.castN_mul K _ _).symm)
    rw [e1, e2]
    exact g

theorem up12 (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (X : List R) (hXg : L1Full.Good K O X) (hX : X.length = 13) (n : Nat) (hn : n ≤ 12) : Stmt K O X n := by
  cases Nat.lt_or_ge n 12 with
  | inl h => exact up11 K O F h1 h10 X hXg hX n (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 12 := Nat.le_antisymm hn h
    subst e
    have g := LCL13.prod_lc12 K O F X hXg hX
    apply BondLC3.scale_cancel K O h1 h10 1
    have e1 : K.mul (LibRing.castN K (1 + 1)) (K.mul (LibRing.castN K ((12 + 2) * (12 + 2)))
        (K.mul (cgc K X X 12) (cgc K X X (12 + 2))))
        = K.mul (LibRing.castN K 392) (K.mul (cgc K X X 12) (cgc K X X 14)) :=
      (K.mul_assoc _ _ _).symm.trans (congrArg (fun t => K.mul t (K.mul (cgc K X X 12) (cgc K X X (12 + 2))))
        (RingZ.castN_mul K _ _).symm)
    have e2 : K.mul (LibRing.castN K (1 + 1)) (K.mul (LibRing.castN K ((12 + 1) * (12 + 3)))
        (K.mul (cgc K X X (12 + 1)) (cgc K X X (12 + 1))))
        = K.mul (LibRing.castN K 390) (K.mul (cgc K X X 13) (cgc K X X 13)) :=
      (K.mul_assoc _ _ _).symm.trans (congrArg (fun t => K.mul t (K.mul (cgc K X X (12 + 1)) (cgc K X X (12 + 1))))
        (RingZ.castN_mul K _ _).symm)
    rw [e1, e2]
    exact g

theorem up13 (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (X : List R) (hXg : L1Full.Good K O X) (hX : X.length = 13) (n : Nat) (hn : n ≤ 13) : Stmt K O X n := by
  cases Nat.lt_or_ge n 13 with
  | inl h => exact up12 K O F h1 h10 X hXg hX n (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 13 := Nat.le_antisymm hn h
    subst e
    exact LCL13.prod_lc13 K O F X hXg hX

theorem up14 (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (X : List R) (hXg : L1Full.Good K O X) (hX : X.length = 13) (n : Nat) (hn : n ≤ 14) : Stmt K O X n := by
  cases Nat.lt_or_ge n 14 with
  | inl h => exact up13 K O F h1 h10 X hXg hX n (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 14 := Nat.le_antisymm hn h
    subst e
    have g := LCL13.prod_lc14 K O F X hXg hX
    apply BondLC3.scale_cancel K O h1 h10 2
    have e1 : K.mul (LibRing.castN K (2 + 1)) (K.mul (LibRing.castN K ((14 + 2) * (14 + 2)))
        (K.mul (cgc K X X 14) (cgc K X X (14 + 2))))
        = K.mul (LibRing.castN K 768) (K.mul (cgc K X X 14) (cgc K X X 16)) :=
      (K.mul_assoc _ _ _).symm.trans (congrArg (fun t => K.mul t (K.mul (cgc K X X 14) (cgc K X X (14 + 2))))
        (RingZ.castN_mul K _ _).symm)
    have e2 : K.mul (LibRing.castN K (2 + 1)) (K.mul (LibRing.castN K ((14 + 1) * (14 + 3)))
        (K.mul (cgc K X X (14 + 1)) (cgc K X X (14 + 1))))
        = K.mul (LibRing.castN K 765) (K.mul (cgc K X X 15) (cgc K X X 15)) :=
      (K.mul_assoc _ _ _).symm.trans (congrArg (fun t => K.mul t (K.mul (cgc K X X (14 + 1)) (cgc K X X (14 + 1))))
        (RingZ.castN_mul K _ _).symm)
    rw [e1, e2]
    exact g

theorem up15 (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (X : List R) (hXg : L1Full.Good K O X) (hX : X.length = 13) (n : Nat) (hn : n ≤ 15) : Stmt K O X n := by
  cases Nat.lt_or_ge n 15 with
  | inl h => exact up14 K O F h1 h10 X hXg hX n (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 15 := Nat.le_antisymm hn h
    subst e
    exact LCL13.prod_lc15 K O F X hXg hX

theorem up16 (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (X : List R) (hXg : L1Full.Good K O X) (hX : X.length = 13) (n : Nat) (hn : n ≤ 16) : Stmt K O X n := by
  cases Nat.lt_or_ge n 16 with
  | inl h => exact up15 K O F h1 h10 X hXg hX n (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 16 := Nat.le_antisymm hn h
    subst e
    exact LCL13.prod_lc16 K O F X hXg hX

theorem up17 (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (X : List R) (hXg : L1Full.Good K O X) (hX : X.length = 13) (n : Nat) (hn : n ≤ 17) : Stmt K O X n := by
  cases Nat.lt_or_ge n 17 with
  | inl h => exact up16 K O F h1 h10 X hXg hX n (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 17 := Nat.le_antisymm hn h
    subst e
    exact LCL13.prod_lc17 K O F X hXg hX

theorem up18 (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (X : List R) (hXg : L1Full.Good K O X) (hX : X.length = 13) (n : Nat) (hn : n ≤ 18) : Stmt K O X n := by
  cases Nat.lt_or_ge n 18 with
  | inl h => exact up17 K O F h1 h10 X hXg hX n (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 18 := Nat.le_antisymm hn h
    subst e
    exact LCL13.prod_lc18 K O F X hXg hX

theorem up19 (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (X : List R) (hXg : L1Full.Good K O X) (hX : X.length = 13) (n : Nat) (hn : n ≤ 19) : Stmt K O X n := by
  cases Nat.lt_or_ge n 19 with
  | inl h => exact up18 K O F h1 h10 X hXg hX n (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 19 := Nat.le_antisymm hn h
    subst e
    exact LCL13.prod_lc19 K O F X hXg hX

theorem up20 (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (X : List R) (hXg : L1Full.Good K O X) (hX : X.length = 13) (n : Nat) (hn : n ≤ 20) : Stmt K O X n := by
  cases Nat.lt_or_ge n 20 with
  | inl h => exact up19 K O F h1 h10 X hXg hX n (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 20 := Nat.le_antisymm hn h
    subst e
    exact LCL13.prod_lc20 K O F X hXg hX

theorem up21 (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (X : List R) (hXg : L1Full.Good K O X) (hX : X.length = 13) (n : Nat) (hn : n ≤ 21) : Stmt K O X n := by
  cases Nat.lt_or_ge n 21 with
  | inl h => exact up20 K O F h1 h10 X hXg hX n (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 21 := Nat.le_antisymm hn h
    subst e
    exact LCL13.prod_lc21 K O F X hXg hX

theorem up22 (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (X : List R) (hXg : L1Full.Good K O X) (hX : X.length = 13) (n : Nat) (hn : n ≤ 22) : Stmt K O X n := by
  cases Nat.lt_or_ge n 22 with
  | inl h => exact up21 K O F h1 h10 X hXg hX n (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 22 := Nat.le_antisymm hn h
    subst e
    exact LCL13.prod_lc22 K O F X hXg hX

theorem up23 (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (X : List R) (hXg : L1Full.Good K O X) (hX : X.length = 13) (n : Nat) (hn : n ≤ 23) : Stmt K O X n := by
  cases Nat.lt_or_ge n 23 with
  | inl h => exact up22 K O F h1 h10 X hXg hX n (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 23 := Nat.le_antisymm hn h
    subst e
    exact LCL13.prod_lc23 K O F X hXg hX

/-- **(A) for every v-good list of length 13, at every index** -/
theorem bond_lc_len13 (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (X : List R) (hXg : L1Full.Good K O X) (hX : X.length = 13) (n : Nat) : Stmt K O X n := by
  cases Nat.lt_or_ge n 24 with
  | inl h => exact up23 K O F h1 h10 X hXg hX n (Nat.le_of_lt_succ h)
  | inr h =>
    apply BondLCBig.bond_lc_big K O h1 X n
    rw [hX]
    exact Nat.le_trans (by decide : 13 + 13 ≤ 24 + 2 + 1) (Nat.add_le_add_right (Nat.add_le_add_right h 2) 1)

end BondLCL13

#print axioms BondLCL13.up6
#print axioms BondLCL13.up7
#print axioms BondLCL13.up8
#print axioms BondLCL13.up9
#print axioms BondLCL13.up10
#print axioms BondLCL13.up11
#print axioms BondLCL13.up12
#print axioms BondLCL13.up13
#print axioms BondLCL13.up14
#print axioms BondLCL13.up15
#print axioms BondLCL13.up16
#print axioms BondLCL13.up17
#print axioms BondLCL13.up18
#print axioms BondLCL13.up19
#print axioms BondLCL13.up20
#print axioms BondLCL13.up21
#print axioms BondLCL13.up22
#print axioms BondLCL13.up23
#print axioms BondLCL13.bond_lc_len13
