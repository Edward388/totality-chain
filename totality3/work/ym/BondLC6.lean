/-
  ym/BondLC6 — T45, G54: the bond-moving product of a v-monotone list satisfies
  (n+2)^2 c_n c_{n+2} ≤ (n+1)(n+3) c_{n+1}^2 for every n ≤ 6 (BondLC5 together with GenA6).
-/
import ym.BondLC5
import ym.GenA6

namespace BondLC6

open YMChain QBinom CgWindow MigdalCone HeatPair

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem bond_lc_le6 (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero)
    (X : List R) (hXg : L1Full.Good K O X) (M : Nat) (hX : X.length = M + 2) (n : Nat) (hn : n ≤ 6) :
    O.le (K.mul (LibRing.castN K ((n + 2) * (n + 2))) (K.mul (cgc K X X n) (cgc K X X (n + 2))))
      (K.mul (LibRing.castN K ((n + 1) * (n + 3))) (K.mul (cgc K X X (n + 1)) (cgc K X X (n + 1)))) := by
  cases Nat.lt_or_ge n 6 with
  | inl h => exact BondLC5.bond_lc_le5 K O F h1 h10 X hXg M hX n (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 6 := Nat.le_antisymm hn h
    subst e
    exact GenA6.prod_lc K O F h1 h10 X hXg M hX

end BondLC6

#print axioms BondLC6.bond_lc_le6
