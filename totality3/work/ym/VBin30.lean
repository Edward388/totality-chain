/-
  ym/VBin30 — T45, G78m 6f-A′-2c: the exact upper binomial bound of order 6 with multiplier 30 on the top term (wider range than VBin6):
    SX30(n) = SA(n) + 30·(n+4)⋯(n+1)·n·(n − 1)·y⁶   (SA, P5 of VBin6)
    cUpS30     SX30(n+1) = (1+y)·SX30(n) + P5(n)·(174 − 30(n − 1)y)
    bin_up30   **720·(1+y)^(n+4) ≤ SX30(n)**  when 5n·y ≤ 29 + 5y
  Lean 4 core only, no axioms.
-/
import ym.VBin6

namespace VBin30

open YMChain LinkIntegral SU2Char VSosP RingD VBin6
open LibRing hiding P

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def SXy (n y : E) : E := .add (SAy n y) (.mul (.mul (.const 30) (.mul (F5 n) (.sub n .one))) (.pow y 6))

set_option maxRecDepth 100000 in
theorem cUp0 : RingD.check (SXy .zero (.var 1)) (.mul (.const 720) (.pow (.add .one (.var 1)) 4)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cUpS : RingD.check (SXy (.add .one (.var 0)) (.var 1))
    (.add (.mul (.add .one (.var 1)) (SXy (.var 0) (.var 1)))
      (.mul (P5 (.var 0) (.var 1)) (.sub (.const 174) (.mul (.mul (.const 30) (.sub (.var 0) .one)) (.var 1))))) = true := by
  decide +kernel

variable (h1 : O.le K.zero K.one)

include h1 in
theorem bin_up30 (y : R) (hy : O.le K.zero y) : ∀ n : Nat,
    O.le (K.mul (K.mul (cN K 5) (cN K n)) y) (K.add (cN K 29) (K.mul (cN K 5) y)) →
    O.le (K.mul (c720 K) (LibRing.pw K (K.add K.one y) (n + 4))) (ev2 K (cN K n) y (SXy (.var 0) (.var 1)))
  | 0, _ => by
    have e := RingD.sound K (asg K [cN K 0, y]) _ _ cUp0
    have e' : ev2 K (cN K 0) y (SXy (.var 0) (.var 1)) = K.mul (c720 K) (LibRing.pw K (K.add K.one y) 4) := e
    rw [show 0 + 4 = 4 by rfl, e']
    exact O.le_refl _
  | n + 1, h => by
    have hn : O.le (K.mul (K.mul (cN K 5) (cN K n)) y) (K.add (cN K 29) (K.mul (cN K 5) y)) := by
      have m := O.mul_le_mul_right _ _ _ (GaussMom.cN_mono K O h1 n (n + 1) (Nat.le_succ n)) hy
      have m5 := O.mul_le_mul_right _ _ _ m (B2Box.cN_nn K O h1 5)
      refine O.le_trans _ _ _ (R2aAbs.leq K O _ _ ?_) (O.le_trans _ _ _ m5 (O.le_trans _ _ _ (R2aAbs.leq K O _ _ ?_) h))
      · generalize cN K n = a
        generalize cN K 5 = b
        lib_ring
      · generalize cN K (n + 1) = a
        generalize cN K 5 = b
        lib_ring
    have ih := bin_up30 y hy n hn
    have e := RingD.sound K (asg K [cN K n, y]) _ _ cUpS
    have s : O.le K.zero (K.add (LibRing.castN K 174) (K.neg (K.mul (K.mul (LibRing.castN K 30) (K.add (cN K n) (K.neg K.one))) y))) := by
      rw [VSosP.castN_eq, VSosP.castN_eq]
      have s6 := O.mul_nonneg _ _ (B2Box.cN_nn K O h1 6) (VHPart.le_sub K O _ _ hn)
      refine O.le_trans _ _ _ s6 (R2aAbs.leq K O _ _ ?_)
      have e174 : cN K 174 = K.mul (cN K 6) (cN K 29) := SU2CharExp.cN_mul K 6 29
      have e30 : cN K 30 = K.mul (cN K 6) (cN K 5) := SU2CharExp.cN_mul K 6 5
      rw [e174, e30]
      generalize cN K n = a
      generalize cN K 6 = b
      generalize cN K 5 = c
      generalize cN K 29 = d
      lib_ring
    have e' : ev2 K (cN K (n + 1)) y (SXy (.var 0) (.var 1))
        = K.add (K.mul (K.add K.one y) (ev2 K (cN K n) y (SXy (.var 0) (.var 1))))
          (K.mul (ev2 K (cN K n) y (P5 (.var 0) (.var 1))) (K.add (LibRing.castN K 174) (K.neg (K.mul (K.mul (LibRing.castN K 30) (K.add (cN K n) (K.neg K.one))) y)))) := e
    have q0 := HeatGoodL.add_nn K O _ _ h1 hy
    have m := O.mul_nonneg _ _ q0 (VHPart.le_sub K O _ _ ih)
    have p := O.mul_nonneg _ _ (p5_nn K O h1 (cN K n) y (B2Box.cN_nn K O h1 n) hy) s
    apply VThetaLo.le_of_sub_nn K O
    refine O.le_trans _ _ _ (HeatGoodL.add_nn K O _ _ m p) (R2aAbs.leq K O _ _ ?_)
    rw [pw_succ, e']
    generalize K.mul (ev2 K (cN K n) y (P5 (.var 0) (.var 1))) (K.add (LibRing.castN K 174) (K.neg (K.mul (K.mul (LibRing.castN K 30) (K.add (cN K n) (K.neg K.one))) y))) = v
    generalize ev2 K (cN K n) y (SXy (.var 0) (.var 1)) = t
    generalize LibRing.pw K (K.add K.one y) (n + 4) = P
    generalize K.add K.one y = q
    generalize c720 K = c
    lib_ring

#print axioms VBin30.cUp0
#print axioms VBin30.cUpS
#print axioms VBin30.bin_up30

end VBin30
