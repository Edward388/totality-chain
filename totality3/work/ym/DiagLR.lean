/-
  ym/DiagLR — T45, G78m 6f-A′-2f: the heat-lr inequality at every truncation length L for n ≥ 1, from its
  eventual form (0 < Q, 20Q ≤ 19).  With the box-truncated Clebsch–Gordan sums of HeatAsmG,
      (n+1)·4·cgc_{n+1}(L)·Q⁴ ≤ (n+2) Q^{2n+3}·4·cgc_n(L)·Q⁴
  is BoxE q L ≥ 0 (n = 2(q+1)) or BoxO p L ≥ 0 (n = 2p+1), and DiagAsmE/DiagAsmO turn
  "≥ 0 for all L ≥ J" into "≥ 0 for all L".
    lr_even, lr_odd
  Lean 4 core only, no axioms.
-/
import ym.DiagAsmE
import ym.HeatN0Box

namespace DiagLR

open YMChain LinkIntegral SU2Char HeatPair ThetaDup2 CgSplit CgCorr HeatR HeatCg HeatWin HeatAsm MigdalCone HeatLRPair
open DiagBox DiagOddBox

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem lr_even (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQne : Q ≠ K.zero)
    (hQ1 : O.le Q K.one) (h19 : O.le (K.mul (cN K 20) Q) (cN K 19)) (q J : Nat)
    (hJ : ∀ d, O.le K.zero (BoxE K Q q (J + d))) (L : Nat) :
    O.le (K.mul (cN K (2 * (q + 1) + 1)) (K.mul (cN K 4)
        (K.mul (cgc K (hl K Q L) (hl K Q L) (2 * (q + 1) + 1)) (pwR K (K.mul Q Q) 2))))
      (K.mul (cN K (2 * (q + 1) + 2)) (K.mul (pwR K Q (4 * (q + 1) + 3)) (K.mul (cN K 4)
        (K.mul (cgc K (hl K Q L) (hl K Q L) (2 * (q + 1))) (pwR K (K.mul Q Q) 2))))) := by
  rw [HeatAsmG.cgc_evenG K Q (q + 1) L, HeatAsmG.cgc_oddG K Q (q + 1) L]
  apply ThetaLow.le_of_sub K O
  refine O.le_trans _ _ _ (DiagAsmE.boxE_nn K O h1 h10 Q hQ0 hQne hQ1 h19 q J hJ L) (N0Close.le_eq K O _ _ ?_)
  rfl

theorem lr_odd (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQne : Q ≠ K.zero)
    (hQ1 : O.le Q K.one) (h19 : O.le (K.mul (cN K 20) Q) (cN K 19)) (p J : Nat)
    (hJ : ∀ d, O.le K.zero (BoxO K Q p (J + d))) (L : Nat) :
    O.le (K.mul (cN K (2 * p + 2)) (K.mul (cN K 4)
        (K.mul (cgc K (hl K Q L) (hl K Q L) (2 * (p + 1))) (pwR K (K.mul Q Q) 2))))
      (K.mul (cN K (2 * p + 3)) (K.mul (pwR K Q (4 * p + 5)) (K.mul (cN K 4)
        (K.mul (cgc K (hl K Q L) (hl K Q L) (2 * p + 1)) (pwR K (K.mul Q Q) 2))))) := by
  rw [HeatAsmG.cgc_evenG K Q (p + 1) L, HeatAsmG.cgc_oddG K Q p L]
  apply ThetaLow.le_of_sub K O
  refine O.le_trans _ _ _ (DiagAsmO.boxO_nn K O h1 h10 Q hQ0 hQne hQ1 h19 p J hJ L) (N0Close.le_eq K O _ _ ?_)
  rfl

end DiagLR

#print axioms DiagLR.lr_even
#print axioms DiagLR.lr_odd
