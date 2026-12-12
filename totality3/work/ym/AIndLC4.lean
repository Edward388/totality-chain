/-
  ym/AIndLC4 — T45, G54: induction columns up to m = 4. For a v-good list x0 :: Y (Y of length at least 2)
  and m ≤ 4, the Turán expression of the tail Y is nonnegative.
-/
import ym.BondLC4
import ym.AInd
import ym.HeatV

namespace AIndLC4

open YMChain QBinom CgWindow MigdalCone HeatPair

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem tail_turan_nn (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero)
    (x0 : R) (Y : List R) (hg : L1Full.Good K O (x0 :: Y)) (M : Nat) (hY : Y.length = M + 2)
    (m : Nat) (hm : m ≤ 4) :
    O.le K.zero (K.add (K.mul (LibRing.castN K ((m + 1) * (m + 3))) (K.mul (cgc K Y Y (m + 1)) (cgc K Y Y (m + 1))))
      (K.neg (K.mul (LibRing.castN K ((m + 2) * (m + 2))) (K.mul (cgc K Y Y m) (cgc K Y Y (m + 2)))))) :=
  HeatV.sub_nn K O _ _ (BondLC4.bond_lc_le4 K O F h1 h10 Y (AInd.good_tail K O x0 Y hg) M hY m hm)

end AIndLC4

#print axioms AIndLC4.tail_turan_nn
