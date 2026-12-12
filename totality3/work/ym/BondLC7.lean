/-
  ym/BondLC7 — T45, G54: the bond-moving product of a v-monotone list satisfies
  (n+2)^2 c_n c_{n+2} ≤ (n+1)(n+3) c_{n+1}^2 for every n ≤ 7 (BondLC6 together with GenA7, scale 15).
-/
import ym.BondLC6
import ym.GenA7

namespace BondLC7

open YMChain QBinom CgWindow MigdalCone HeatPair

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem bond_lc_le7 (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero)
    (X : List R) (hXg : L1Full.Good K O X) (M : Nat) (hX : X.length = M + 2) (n : Nat) (hn : n ≤ 7) :
    O.le (K.mul (LibRing.castN K ((n + 2) * (n + 2))) (K.mul (cgc K X X n) (cgc K X X (n + 2))))
      (K.mul (LibRing.castN K ((n + 1) * (n + 3))) (K.mul (cgc K X X (n + 1)) (cgc K X X (n + 1)))) := by
  cases Nat.lt_or_ge n 7 with
  | inl h => exact BondLC6.bond_lc_le6 K O F h1 h10 X hXg M hX n (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 7 := Nat.le_antisymm hn h
    subst e
    have g := GenA7.prod_lc K O F h1 h10 X hXg M hX
    apply BondLC3.scale_cancel K O h1 h10 14
    have e1 : K.mul (LibRing.castN K (14 + 1)) (K.mul (LibRing.castN K ((7 + 2) * (7 + 2)))
        (K.mul (cgc K X X 7) (cgc K X X (7 + 2))))
        = K.mul (LibRing.castN K 1215) (K.mul (cgc K X X 7) (cgc K X X 9)) := by
      show K.mul (LibRing.castN K 15) (K.mul (LibRing.castN K 81) (K.mul (cgc K X X 7) (cgc K X X 9))) = _
      lib_ring
    have e2 : K.mul (LibRing.castN K (14 + 1)) (K.mul (LibRing.castN K ((7 + 1) * (7 + 3)))
        (K.mul (cgc K X X (7 + 1)) (cgc K X X (7 + 1))))
        = K.mul (LibRing.castN K 1200) (K.mul (cgc K X X 8) (cgc K X X 8)) := by
      show K.mul (LibRing.castN K 15) (K.mul (LibRing.castN K 80) (K.mul (cgc K X X 8) (cgc K X X 8))) = _
      lib_ring
    rw [e1, e2]
    exact g

end BondLC7

#print axioms BondLC7.bond_lc_le7
