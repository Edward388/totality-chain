/-
  ym/BondLC3 — T45, G54: the bond-moving product of a v-monotone list satisfies
  (n+2)^2 c_n c_{n+2} ≤ (n+1)(n+3) c_{n+1}^2 for every n ≤ 3 (uniform statement collecting LC0, A1, A2, GenA3).
-/
import ym.GenA3

namespace BondLC3

open YMChain QBinom CgWindow MigdalCone HeatPair

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem scale_cancel (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (d : Nat) (a b : R)
    (h : O.le (K.mul (LibRing.castN K (d + 1)) a) (K.mul (LibRing.castN K (d + 1)) b)) : O.le a b := by
  have p := SU2CharExp.pos_of_ge_one K O h1 h10 (d + 1) (Nat.succ_le_succ (Nat.zero_le d))
  apply O.pos_cancel _ _ _ p.1 p.2
  have e1 : K.mul a (SU2Char.cN K (d + 1)) = K.mul (LibRing.castN K (d + 1)) a := by
    show K.mul a (LibRing.castN K (d + 1)) = K.mul (LibRing.castN K (d + 1)) a
    lib_ring
  have e2 : K.mul b (SU2Char.cN K (d + 1)) = K.mul (LibRing.castN K (d + 1)) b := by
    show K.mul b (LibRing.castN K (d + 1)) = K.mul (LibRing.castN K (d + 1)) b
    lib_ring
  rw [e1, e2]
  exact h

theorem bond_lc_le3 (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero)
    (X : List R) (hXg : L1Full.Good K O X) (M : Nat) (hX : X.length = M + 2) (n : Nat) (hn : n ≤ 3) :
    O.le (K.mul (LibRing.castN K ((n + 2) * (n + 2))) (K.mul (cgc K X X n) (cgc K X X (n + 2))))
      (K.mul (LibRing.castN K ((n + 1) * (n + 3))) (K.mul (cgc K X X (n + 1)) (cgc K X X (n + 1)))) := by
  cases n with
  | zero =>
    have h := LC0.prod_lc0 K O F X hXg M hX
    have e1 : K.mul (LibRing.castN K ((0 + 2) * (0 + 2))) (K.mul (cgc K X X 0) (cgc K X X (0 + 2)))
        = K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.mul (cgc K X X 0) (cgc K X X 2)) := by
      show K.mul (LibRing.castN K 4) (K.mul (cgc K X X 0) (cgc K X X 2)) = _
      lib_ring
    have e2 : K.mul (LibRing.castN K ((0 + 1) * (0 + 3))) (K.mul (cgc K X X (0 + 1)) (cgc K X X (0 + 1)))
        = K.mul (K.add (K.add K.one K.one) K.one) (K.mul (cgc K X X 1) (cgc K X X 1)) := by
      show K.mul (LibRing.castN K 3) (K.mul (cgc K X X 1) (cgc K X X 1)) = _
      lib_ring
    rw [e1, e2]
    exact h
  | succ n =>
    cases n with
    | zero => exact A1.prod_lc1 K O F h1 X hXg M hX
    | succ n =>
      cases n with
      | zero => exact A2.prod_lc2 K O F h1 X hXg M hX
      | succ n =>
        cases n with
        | zero =>
          have h := GenA3.prod_lc K O F h1 h10 X hXg M hX
          apply scale_cancel K O h1 h10 2
          have e1 : K.mul (LibRing.castN K (2 + 1)) (K.mul (LibRing.castN K ((0 + 1 + 1 + 1 + 2) * (0 + 1 + 1 + 1 + 2)))
              (K.mul (cgc K X X (0 + 1 + 1 + 1)) (cgc K X X (0 + 1 + 1 + 1 + 2))))
              = K.mul (LibRing.castN K 75) (K.mul (cgc K X X 3) (cgc K X X 5)) := by
            show K.mul (LibRing.castN K 3) (K.mul (LibRing.castN K 25) (K.mul (cgc K X X 3) (cgc K X X 5))) = _
            lib_ring
          have e2 : K.mul (LibRing.castN K (2 + 1)) (K.mul (LibRing.castN K ((0 + 1 + 1 + 1 + 1) * (0 + 1 + 1 + 1 + 3)))
              (K.mul (cgc K X X (0 + 1 + 1 + 1 + 1)) (cgc K X X (0 + 1 + 1 + 1 + 1))))
              = K.mul (LibRing.castN K 72) (K.mul (cgc K X X 4) (cgc K X X 4)) := by
            show K.mul (LibRing.castN K 3) (K.mul (LibRing.castN K 24) (K.mul (cgc K X X 4) (cgc K X X 4))) = _
            lib_ring
          rw [e1, e2]
          exact h
        | succ n => exact absurd hn (by
            intro h'
            exact Nat.not_succ_le_zero n (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h'))))

end BondLC3

#print axioms BondLC3.scale_cancel
#print axioms BondLC3.bond_lc_le3
