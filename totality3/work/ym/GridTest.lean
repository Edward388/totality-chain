import ym.GridCell
namespace GridTest
open YMChain LinkIntegral SU2Char GridCell
variable {R : Type} (K : DetChain.CRing R) (O : ORing K)
theorem cell0 (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (i : R) (hi : K.mul (cN K 4096) i = K.one) (hi0 : O.le K.zero i)
    (Q : R) (hQ1 : O.le (K.mul (cN K 2457) i) Q) (hQ2 : O.le Q (K.mul (cN K 2499) i)) :
    ∀ n, 1 ≤ n → O.le (SmallQ.sumF K (SmallQ.tN K Q) 0 n) (SmallQ.sumF K (SmallQ.tP K Q) 0 n) :=
  cell K O F h1 h10 4096 2457 2499 25 1 1 i hi hi0 Q hQ1 hQ2 (by decide) (by decide) (by decide) (by decide) (by decide)
end GridTest
#print axioms GridTest.cell0
