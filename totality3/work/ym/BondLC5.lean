/-
  ym/BondLC5 — T45, G54: the bond-moving product of a v-monotone list satisfies
  (n+2)^2 c_n c_{n+2} ≤ (n+1)(n+3) c_{n+1}^2 for every n ≤ 5 (BondLC4 together with GenA5).
-/
import ym.BondLC4
import ym.GenA5

namespace BondLC5

open YMChain QBinom CgWindow MigdalCone HeatPair

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem bond_lc_le5 (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero)
    (X : List R) (hXg : L1Full.Good K O X) (M : Nat) (hX : X.length = M + 2) (n : Nat) (hn : n ≤ 5) :
    O.le (K.mul (LibRing.castN K ((n + 2) * (n + 2))) (K.mul (cgc K X X n) (cgc K X X (n + 2))))
      (K.mul (LibRing.castN K ((n + 1) * (n + 3))) (K.mul (cgc K X X (n + 1)) (cgc K X X (n + 1)))) := by
  cases Nat.lt_or_ge n 5 with
  | inl h => exact BondLC4.bond_lc_le4 K O F h1 h10 X hXg M hX n (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 5 := Nat.le_antisymm hn h
    subst e
    have g := GenA5.prod_lc K O F h1 h10 X hXg M hX
    apply BondLC3.scale_cancel K O h1 h10 1
    have e1 : K.mul (LibRing.castN K (1 + 1)) (K.mul (LibRing.castN K ((5 + 2) * (5 + 2)))
        (K.mul (cgc K X X 5) (cgc K X X (5 + 2))))
        = K.mul (LibRing.castN K 98) (K.mul (cgc K X X 5) (cgc K X X 7)) := by
      show K.mul (LibRing.castN K 2) (K.mul (LibRing.castN K 49) (K.mul (cgc K X X 5) (cgc K X X 7))) = _
      lib_ring
    have e2 : K.mul (LibRing.castN K (1 + 1)) (K.mul (LibRing.castN K ((5 + 1) * (5 + 3)))
        (K.mul (cgc K X X (5 + 1)) (cgc K X X (5 + 1))))
        = K.mul (LibRing.castN K 96) (K.mul (cgc K X X 6) (cgc K X X 6)) := by
      show K.mul (LibRing.castN K 2) (K.mul (LibRing.castN K 48) (K.mul (cgc K X X 6) (cgc K X X 6))) = _
      lib_ring
    rw [e1, e2]
    exact g

end BondLC5

#print axioms BondLC5.bond_lc_le5
