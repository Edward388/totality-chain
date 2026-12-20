/-
  ym/VBin6 — T45, G78m 6f-A′-2c: the binomial bounds of order 6 for 720·(1 + y)^(n+4), used to widen the concavity of VLrConc.
  SA(n) = Σ_{k<6} 720·C(n+4, k)·y^k (falling products), P5(n) = (n+4)(n+3)(n+2)(n+1)·n·y⁶:
    cLo0, cLoS   720(1+y)⁴ = SA(0),   (1+y)·SA(n) = SA(n+1) + 6·P5(n)
    bin_lo6      **SA(n) ≤ 720·(1+y)^(n+4)**
    cUpS         SX(n+1) = (1+y)·SX(n) + P5(n)·(24 − 5(n−1)y)  for SX = SA + 5(n+4)⋯(n+1)·n·(n−1)·y⁶
    bin_up6      **720·(1+y)^(n+4) ≤ SB(n) = SA(n) + 5(n+4)⋯(n+1)·n·n·y⁶**  when 5n·y ≤ 24 + 5y
  Lean 4 core only, no axioms.
-/
import ym.VLrConc

namespace VBin6

open YMChain LinkIntegral SU2Char VSosP RingD
open LibRing hiding P

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- the falling products (n+4)(n+3)⋯ -/
def F1 (n : E) : E := .add n (.const 4)
def F2 (n : E) : E := .mul (F1 n) (.add n (.const 3))
def F3 (n : E) : E := .mul (F2 n) (.add n (.const 2))
def F4 (n : E) : E := .mul (F3 n) (.add n (.const 1))
def F5 (n : E) : E := .mul (F4 n) n

def SAy (n y : E) : E :=
  .add (.add (.add (.add (.add (.const 720) (.mul (.mul (.const 720) (F1 n)) y)) (.mul (.mul (.const 360) (F2 n)) (.pow y 2)))
    (.mul (.mul (.const 120) (F3 n)) (.pow y 3))) (.mul (.mul (.const 30) (F4 n)) (.pow y 4))) (.mul (.mul (.const 6) (F5 n)) (.pow y 5))

def P5 (n y : E) : E := .mul (F5 n) (.pow y 6)

def SXy (n y : E) : E := .add (SAy n y) (.mul (.mul (.const 5) (.mul (F5 n) (.sub n .one))) (.pow y 6))

def SBy (n y : E) : E := .add (SAy n y) (.mul (.mul (.const 5) (.mul (F5 n) n)) (.pow y 6))

def ev2 (N y : R) (e : E) : R := eval K (asg K [N, y]) e

set_option maxRecDepth 100000 in
theorem cLo0 : RingD.check (.mul (.const 720) (.pow (.add .one (.var 1)) 4)) (SAy .zero (.var 1)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cLoS : RingD.check (.mul (.add .one (.var 1)) (SAy (.var 0) (.var 1)))
    (.add (SAy (.add .one (.var 0)) (.var 1)) (.mul (.const 6) (P5 (.var 0) (.var 1)))) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cUp0 : RingD.check (SXy .zero (.var 1)) (.mul (.const 720) (.pow (.add .one (.var 1)) 4)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cUpS : RingD.check (SXy (.add .one (.var 0)) (.var 1))
    (.add (.mul (.add .one (.var 1)) (SXy (.var 0) (.var 1)))
      (.mul (P5 (.var 0) (.var 1)) (.sub (.const 24) (.mul (.mul (.const 5) (.sub (.var 0) .one)) (.var 1))))) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cBX : RingD.check (.sub (SBy (.var 0) (.var 1)) (SXy (.var 0) (.var 1))) (.mul (.const 5) (P5 (.var 0) (.var 1))) = true := by
  decide +kernel

variable (h1 : O.le K.zero K.one)

def c720 : R := LibRing.castN K 720

include h1 in
theorem p5_nn (N y : R) (hN : O.le K.zero N) (hy : O.le K.zero y) : O.le K.zero (ev2 K N y (P5 (.var 0) (.var 1))) := by
  have c : ∀ k, O.le K.zero (LibRing.castN K k) := fun k => by rw [VSosP.castN_eq]; exact B2Box.cN_nn K O h1 k
  exact O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (HeatGoodL.add_nn K O _ _ hN (c 4))
    (HeatGoodL.add_nn K O _ _ hN (c 3))) (HeatGoodL.add_nn K O _ _ hN (c 2))) (HeatGoodL.add_nn K O _ _ hN (c 1))) hN)
    (VSosP.pw_nn K O y h1 hy 6)

theorem pw_succ (q : R) (n : Nat) : LibRing.pw K q (n + 1 + 4) = K.mul (LibRing.pw K q (n + 4)) q := by
  rw [show n + 1 + 4 = n + 4 + 1 by lib_nat]
  rfl

include h1 in
theorem bin_lo6 (y : R) (hy : O.le K.zero y) : ∀ n : Nat,
    O.le (ev2 K (cN K n) y (SAy (.var 0) (.var 1))) (K.mul (c720 K) (LibRing.pw K (K.add K.one y) (n + 4)))
  | 0 => by
    have e := RingD.sound K (asg K [cN K 0, y]) _ _ cLo0
    have e' : K.mul (c720 K) (LibRing.pw K (K.add K.one y) 4) = ev2 K (cN K 0) y (SAy (.var 0) (.var 1)) := e
    rw [show 0 + 4 = 4 by rfl, e']
    exact O.le_refl _
  | n + 1 => by
    have ih := bin_lo6 y hy n
    have e := RingD.sound K (asg K [cN K n, y]) _ _ cLoS
    have e' : K.mul (K.add K.one y) (ev2 K (cN K n) y (SAy (.var 0) (.var 1)))
        = K.add (ev2 K (cN K (n + 1)) y (SAy (.var 0) (.var 1))) (K.mul (LibRing.castN K 6) (ev2 K (cN K n) y (P5 (.var 0) (.var 1)))) := e
    have q0 := HeatGoodL.add_nn K O _ _ h1 hy
    have m := O.mul_nonneg _ _ q0 (VHPart.le_sub K O _ _ ih)
    have c6 : O.le K.zero (LibRing.castN K 6) := by rw [VSosP.castN_eq]; exact B2Box.cN_nn K O h1 6
    have p := O.mul_nonneg _ _ c6 (p5_nn K O h1 (cN K n) y (B2Box.cN_nn K O h1 n) hy)
    apply VThetaLo.le_of_sub_nn K O
    refine O.le_trans _ _ _ (HeatGoodL.add_nn K O _ _ m p) (R2aAbs.leq K O _ _ ?_)
    rw [pw_succ]
    generalize ev2 K (cN K (n + 1)) y (SAy (.var 0) (.var 1)) = u at e' ⊢
    generalize K.mul (LibRing.castN K 6) (ev2 K (cN K n) y (P5 (.var 0) (.var 1))) = v at e' ⊢
    generalize ev2 K (cN K n) y (SAy (.var 0) (.var 1)) = t at e' ⊢
    generalize LibRing.pw K (K.add K.one y) (n + 4) = P
    generalize K.add K.one y = q at e' ⊢
    generalize c720 K = c
    have e3 : u = K.add (K.mul q t) (K.neg v) := by
      rw [e']
      lib_ring
    rw [e3]
    lib_ring

include h1 in
theorem bin_upX (y : R) (hy : O.le K.zero y) : ∀ n : Nat,
    O.le (K.mul (K.mul (cN K 5) (cN K n)) y) (K.add (cN K 24) (K.mul (cN K 5) y)) →
    O.le (K.mul (c720 K) (LibRing.pw K (K.add K.one y) (n + 4))) (ev2 K (cN K n) y (SXy (.var 0) (.var 1)))
  | 0, _ => by
    have e := RingD.sound K (asg K [cN K 0, y]) _ _ cUp0
    have e' : ev2 K (cN K 0) y (SXy (.var 0) (.var 1)) = K.mul (c720 K) (LibRing.pw K (K.add K.one y) 4) := e
    rw [show 0 + 4 = 4 by rfl, e']
    exact O.le_refl _
  | n + 1, h => by
    have hn : O.le (K.mul (K.mul (cN K 5) (cN K n)) y) (K.add (cN K 24) (K.mul (cN K 5) y)) := by
      have m := O.mul_le_mul_right _ _ _ (GaussMom.cN_mono K O h1 n (n + 1) (Nat.le_succ n)) hy
      have m5 := O.mul_le_mul_right _ _ _ m (B2Box.cN_nn K O h1 5)
      refine O.le_trans _ _ _ (R2aAbs.leq K O _ _ ?_) (O.le_trans _ _ _ m5 (O.le_trans _ _ _ (R2aAbs.leq K O _ _ ?_) h))
      · generalize cN K n = a
        generalize cN K 5 = b
        lib_ring
      · generalize cN K (n + 1) = a
        generalize cN K 5 = b
        lib_ring
    have ih := bin_upX y hy n hn
    have e := RingD.sound K (asg K [cN K n, y]) _ _ cUpS
    have s : O.le K.zero (K.add (LibRing.castN K 24) (K.neg (K.mul (K.mul (LibRing.castN K 5) (K.add (cN K n) (K.neg K.one))) y))) := by
      rw [VSosP.castN_eq, VSosP.castN_eq]
      refine O.le_trans _ _ _ (VHPart.le_sub K O _ _ hn) (R2aAbs.leq K O _ _ ?_)
      generalize cN K n = a
      generalize cN K 5 = b
      generalize cN K 24 = c
      lib_ring
    have e' : ev2 K (cN K (n + 1)) y (SXy (.var 0) (.var 1))
        = K.add (K.mul (K.add K.one y) (ev2 K (cN K n) y (SXy (.var 0) (.var 1))))
          (K.mul (ev2 K (cN K n) y (P5 (.var 0) (.var 1))) (K.add (LibRing.castN K 24) (K.neg (K.mul (K.mul (LibRing.castN K 5) (K.add (cN K n) (K.neg K.one))) y)))) := e
    have q0 := HeatGoodL.add_nn K O _ _ h1 hy
    have m := O.mul_nonneg _ _ q0 (VHPart.le_sub K O _ _ ih)
    have p := O.mul_nonneg _ _ (p5_nn K O h1 (cN K n) y (B2Box.cN_nn K O h1 n) hy) s
    apply VThetaLo.le_of_sub_nn K O
    refine O.le_trans _ _ _ (HeatGoodL.add_nn K O _ _ m p) (R2aAbs.leq K O _ _ ?_)
    rw [pw_succ, e']
    generalize K.mul (ev2 K (cN K n) y (P5 (.var 0) (.var 1))) (K.add (LibRing.castN K 24) (K.neg (K.mul (K.mul (LibRing.castN K 5) (K.add (cN K n) (K.neg K.one))) y))) = v
    generalize ev2 K (cN K n) y (SXy (.var 0) (.var 1)) = t
    generalize LibRing.pw K (K.add K.one y) (n + 4) = P
    generalize K.add K.one y = q
    generalize c720 K = c
    lib_ring

include h1 in
theorem bin_up6 (y : R) (hy : O.le K.zero y) (n : Nat)
    (h : O.le (K.mul (K.mul (cN K 5) (cN K n)) y) (K.add (cN K 24) (K.mul (cN K 5) y))) :
    O.le (K.mul (c720 K) (LibRing.pw K (K.add K.one y) (n + 4))) (ev2 K (cN K n) y (SBy (.var 0) (.var 1))) := by
  have a := bin_upX K O h1 y hy n h
  have e := RingD.sound K (asg K [cN K n, y]) _ _ cBX
  have e' : K.add (ev2 K (cN K n) y (SBy (.var 0) (.var 1))) (K.neg (ev2 K (cN K n) y (SXy (.var 0) (.var 1))))
      = K.mul (LibRing.castN K 5) (ev2 K (cN K n) y (P5 (.var 0) (.var 1))) := e
  have c5 : O.le K.zero (LibRing.castN K 5) := by rw [VSosP.castN_eq]; exact B2Box.cN_nn K O h1 5
  have d := O.mul_nonneg _ _ c5 (p5_nn K O h1 (cN K n) y (B2Box.cN_nn K O h1 n) hy)
  rw [← e'] at d
  exact O.le_trans _ _ _ a (VThetaLo.le_of_sub_nn K O _ _ d)

#print axioms VBin6.cLo0
#print axioms VBin6.cLoS
#print axioms VBin6.cUp0
#print axioms VBin6.cUpS
#print axioms VBin6.cBX
#print axioms VBin6.bin_lo6
#print axioms VBin6.bin_upX
#print axioms VBin6.bin_up6

end VBin6
