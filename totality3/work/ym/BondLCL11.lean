/-
  ym/BondLCL11 — T45, G54: (A) for v-good lists of length 11 at every index n:
    (n+2)² c_n c_{n+2} ≤ (n+1)(n+3) c_{n+1}²  for c = X·X.
  n ≤ 6: BondLC6 (every length); 7 ≤ n ≤ 19: LCL11n<n>.prod_lc<n> (kernel-checked D·D certificates, common
  denominators cancelled by BondLC3.scale_cancel); n ≥ 20: BondLCBig (both sides vanish). Lean 4 core only, no axioms.
-/
import ym.BondLC6
import ym.BondLC3
import ym.BondLCBig
import ym.LCL11n7
import ym.LCL11n8
import ym.LCL11n9
import ym.LCL11n10
import ym.LCL11n11
import ym.LCL11n12
import ym.LCL11n13
import ym.LCL11n14
import ym.LCL11n15
import ym.LCL11n16
import ym.LCL11n17
import ym.LCL11n18
import ym.LCL11n19

namespace BondLCL11

open YMChain SU2Char HeatPair MigdalCone LinkIntegral

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def Stmt (X : List R) (n : Nat) : Prop :=
  O.le (K.mul (LibRing.castN K ((n + 2) * (n + 2))) (K.mul (cgc K X X n) (cgc K X X (n + 2))))
    (K.mul (LibRing.castN K ((n + 1) * (n + 3))) (K.mul (cgc K X X (n + 1)) (cgc K X X (n + 1))))

theorem up6 (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (X : List R) (hXg : L1Full.Good K O X) (hX : X.length = 11) (n : Nat) (hn : n ≤ 6) : Stmt K O X n :=
  BondLC6.bond_lc_le6 K O F h1 h10 X hXg 9 hX n hn

theorem up7 (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (X : List R) (hXg : L1Full.Good K O X) (hX : X.length = 11) (n : Nat) (hn : n ≤ 7) : Stmt K O X n := by
  cases Nat.lt_or_ge n 7 with
  | inl h => exact up6 K O F h1 h10 X hXg hX n (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 7 := Nat.le_antisymm hn h
    subst e
    have g := LCL11.prod_lc7 K O F X hXg hX
    apply BondLC3.scale_cancel K O h1 h10 16
    have e1 : K.mul (LibRing.castN K (16 + 1)) (K.mul (LibRing.castN K ((7 + 2) * (7 + 2)))
        (K.mul (cgc K X X 7) (cgc K X X (7 + 2))))
        = K.mul (LibRing.castN K 1377) (K.mul (cgc K X X 7) (cgc K X X 9)) := by
      show K.mul (LibRing.castN K 17) (K.mul (LibRing.castN K 81) (K.mul (cgc K X X 7) (cgc K X X 9))) = _
      lib_ring
    have e2 : K.mul (LibRing.castN K (16 + 1)) (K.mul (LibRing.castN K ((7 + 1) * (7 + 3)))
        (K.mul (cgc K X X (7 + 1)) (cgc K X X (7 + 1))))
        = K.mul (LibRing.castN K 1360) (K.mul (cgc K X X 8) (cgc K X X 8)) := by
      show K.mul (LibRing.castN K 17) (K.mul (LibRing.castN K 80) (K.mul (cgc K X X 8) (cgc K X X 8))) = _
      lib_ring
    rw [e1, e2]
    exact g

theorem up8 (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (X : List R) (hXg : L1Full.Good K O X) (hX : X.length = 11) (n : Nat) (hn : n ≤ 8) : Stmt K O X n := by
  cases Nat.lt_or_ge n 8 with
  | inl h => exact up7 K O F h1 h10 X hXg hX n (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 8 := Nat.le_antisymm hn h
    subst e
    have g := LCL11.prod_lc8 K O F X hXg hX
    apply BondLC3.scale_cancel K O h1 h10 14
    have e1 : K.mul (LibRing.castN K (14 + 1)) (K.mul (LibRing.castN K ((8 + 2) * (8 + 2)))
        (K.mul (cgc K X X 8) (cgc K X X (8 + 2))))
        = K.mul (LibRing.castN K 1500) (K.mul (cgc K X X 8) (cgc K X X 10)) := by
      show K.mul (LibRing.castN K 15) (K.mul (LibRing.castN K 100) (K.mul (cgc K X X 8) (cgc K X X 10))) = _
      lib_ring
    have e2 : K.mul (LibRing.castN K (14 + 1)) (K.mul (LibRing.castN K ((8 + 1) * (8 + 3)))
        (K.mul (cgc K X X (8 + 1)) (cgc K X X (8 + 1))))
        = K.mul (LibRing.castN K 1485) (K.mul (cgc K X X 9) (cgc K X X 9)) := by
      show K.mul (LibRing.castN K 15) (K.mul (LibRing.castN K 99) (K.mul (cgc K X X 9) (cgc K X X 9))) = _
      lib_ring
    rw [e1, e2]
    exact g

theorem up9 (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (X : List R) (hXg : L1Full.Good K O X) (hX : X.length = 11) (n : Nat) (hn : n ≤ 9) : Stmt K O X n := by
  cases Nat.lt_or_ge n 9 with
  | inl h => exact up8 K O F h1 h10 X hXg hX n (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 9 := Nat.le_antisymm hn h
    subst e
    exact LCL11.prod_lc9 K O F X hXg hX

theorem up10 (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (X : List R) (hXg : L1Full.Good K O X) (hX : X.length = 11) (n : Nat) (hn : n ≤ 10) : Stmt K O X n := by
  cases Nat.lt_or_ge n 10 with
  | inl h => exact up9 K O F h1 h10 X hXg hX n (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 10 := Nat.le_antisymm hn h
    subst e
    exact LCL11.prod_lc10 K O F X hXg hX

theorem up11 (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (X : List R) (hXg : L1Full.Good K O X) (hX : X.length = 11) (n : Nat) (hn : n ≤ 11) : Stmt K O X n := by
  cases Nat.lt_or_ge n 11 with
  | inl h => exact up10 K O F h1 h10 X hXg hX n (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 11 := Nat.le_antisymm hn h
    subst e
    exact LCL11.prod_lc11 K O F X hXg hX

theorem up12 (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (X : List R) (hXg : L1Full.Good K O X) (hX : X.length = 11) (n : Nat) (hn : n ≤ 12) : Stmt K O X n := by
  cases Nat.lt_or_ge n 12 with
  | inl h => exact up11 K O F h1 h10 X hXg hX n (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 12 := Nat.le_antisymm hn h
    subst e
    exact LCL11.prod_lc12 K O F X hXg hX

theorem up13 (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (X : List R) (hXg : L1Full.Good K O X) (hX : X.length = 11) (n : Nat) (hn : n ≤ 13) : Stmt K O X n := by
  cases Nat.lt_or_ge n 13 with
  | inl h => exact up12 K O F h1 h10 X hXg hX n (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 13 := Nat.le_antisymm hn h
    subst e
    exact LCL11.prod_lc13 K O F X hXg hX

theorem up14 (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (X : List R) (hXg : L1Full.Good K O X) (hX : X.length = 11) (n : Nat) (hn : n ≤ 14) : Stmt K O X n := by
  cases Nat.lt_or_ge n 14 with
  | inl h => exact up13 K O F h1 h10 X hXg hX n (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 14 := Nat.le_antisymm hn h
    subst e
    exact LCL11.prod_lc14 K O F X hXg hX

theorem up15 (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (X : List R) (hXg : L1Full.Good K O X) (hX : X.length = 11) (n : Nat) (hn : n ≤ 15) : Stmt K O X n := by
  cases Nat.lt_or_ge n 15 with
  | inl h => exact up14 K O F h1 h10 X hXg hX n (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 15 := Nat.le_antisymm hn h
    subst e
    exact LCL11.prod_lc15 K O F X hXg hX

theorem up16 (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (X : List R) (hXg : L1Full.Good K O X) (hX : X.length = 11) (n : Nat) (hn : n ≤ 16) : Stmt K O X n := by
  cases Nat.lt_or_ge n 16 with
  | inl h => exact up15 K O F h1 h10 X hXg hX n (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 16 := Nat.le_antisymm hn h
    subst e
    exact LCL11.prod_lc16 K O F X hXg hX

theorem up17 (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (X : List R) (hXg : L1Full.Good K O X) (hX : X.length = 11) (n : Nat) (hn : n ≤ 17) : Stmt K O X n := by
  cases Nat.lt_or_ge n 17 with
  | inl h => exact up16 K O F h1 h10 X hXg hX n (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 17 := Nat.le_antisymm hn h
    subst e
    exact LCL11.prod_lc17 K O F X hXg hX

theorem up18 (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (X : List R) (hXg : L1Full.Good K O X) (hX : X.length = 11) (n : Nat) (hn : n ≤ 18) : Stmt K O X n := by
  cases Nat.lt_or_ge n 18 with
  | inl h => exact up17 K O F h1 h10 X hXg hX n (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 18 := Nat.le_antisymm hn h
    subst e
    exact LCL11.prod_lc18 K O F X hXg hX

theorem up19 (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (X : List R) (hXg : L1Full.Good K O X) (hX : X.length = 11) (n : Nat) (hn : n ≤ 19) : Stmt K O X n := by
  cases Nat.lt_or_ge n 19 with
  | inl h => exact up18 K O F h1 h10 X hXg hX n (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 19 := Nat.le_antisymm hn h
    subst e
    exact LCL11.prod_lc19 K O F X hXg hX

/-- **(A) for every v-good list of length 11, at every index** -/
theorem bond_lc_len11 (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (X : List R) (hXg : L1Full.Good K O X) (hX : X.length = 11) (n : Nat) : Stmt K O X n := by
  cases Nat.lt_or_ge n 20 with
  | inl h => exact up19 K O F h1 h10 X hXg hX n (Nat.le_of_lt_succ h)
  | inr h =>
    apply BondLCBig.bond_lc_big K O h1 X n
    rw [hX]
    exact Nat.le_trans (by decide : 11 + 11 ≤ 20 + 2 + 1) (Nat.add_le_add_right (Nat.add_le_add_right h 2) 1)

end BondLCL11

#print axioms BondLCL11.up6
#print axioms BondLCL11.up7
#print axioms BondLCL11.up8
#print axioms BondLCL11.up9
#print axioms BondLCL11.up10
#print axioms BondLCL11.up11
#print axioms BondLCL11.up12
#print axioms BondLCL11.up13
#print axioms BondLCL11.up14
#print axioms BondLCL11.up15
#print axioms BondLCL11.up16
#print axioms BondLCL11.up17
#print axioms BondLCL11.up18
#print axioms BondLCL11.up19
#print axioms BondLCL11.bond_lc_len11
