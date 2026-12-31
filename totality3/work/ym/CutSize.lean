/-
  ym/CutSize — T45, CL1-b3 (Band0, region of BandP, step 47m-14f): the size of what is cut from the kernel of the box, as a condition on numbers.
  A step is cut if its energy is at least D or if a tree link has real part ≤ 0.  e d is the exponential of K₀, E the largest value of the exponential of the action.
    ex_up    the truncated exponential increases with the order
    ma_e     Ma = K₀ + 2 M', M' the bound of the action with the doubled couplings
    big      **θ exp(Ma − D) ≤ δ e d E if θ (1 + 2 ε) ≤ δ 2^D**
    hu       **V − U ≤ δ e d E if moreover 2^(−4 k₀) ≤ δ**
  This is the hypothesis hU of ym/BoxCut.  So δ is as small as a power of 2 with exponent D or 4 k₀.  Lean 4 core only, no axioms.
-/
import ym.CutWt
import ym.LoBox
import ym.BoxNum
import ym.CellPick
import ym.SlicePath
import ym.StepVal
import ym.B3Box

namespace CutSize

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open EnBase (Cp E0)
open KerPt (tl Vp)
open StepCut (kc)
open SU2Char (cN)
open ExpGain (ex ex_nn)
open ExpSwap (Bd)
open TreeExp (T4)
open TrunStep (Mx)
open SliceGp (Cf)
open CutWt (Bt rb)

theorem ex_up (N : Nat) (x : Q) (hx : ratO.le ratR.zero x) : ∀ j, ratO.le (ex N x) (ex (N + j) x)
  | 0 => ratO.le_refl _
  | j + 1 => by
    refine ratO.le_trans _ _ _ (ex_up N x hx j) (of_cert ratR ratO _ _ _ (ExpGain.tk_nn x hx (N + j + 1)) ?_)
    show ratR.add (ratR.add (ex (N + j) x) (ExpGain.tk x (N + j + 1))) (ratR.neg (ex (N + j) x)) = _
    generalize ex (N + j) x = u
    lib_ring

theorem ma_e (a b : Q) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) (K0 : Q) :
    KerPt.Ma a b L P K0 = ratR.add K0 (ratR.add (Mx (ratR.add a a) (ratR.add b b) L P) (Mx (ratR.add a a) (ratR.add b b) L P)) := by
  unfold KerPt.Ma StepForm.Mc Mx
  generalize cN ratR L.length = x
  generalize cN ratR P.length = y
  lib_ring

/-- the algebra -/
theorem alg (θ u v ed Ex δ g c : Q) (θ0 : ratO.le ratR.zero θ) (q0 : ratO.le ratR.zero (ratR.mul ed Ex)) (v0 : YMChain.Pos ratR ratO v) (δ0 : ratO.le ratR.zero δ) (h1 : ratO.le (ratR.mul u v) (ratR.mul c (ratR.mul ed Ex)))
    (h2 : ratO.le (ratR.mul θ c) (ratR.mul δ g)) (h3 : ratO.le g v) : ratO.le (ratR.mul θ u) (ratR.mul δ (ratR.mul ed Ex)) := by
  refine B3Box.cancelN ratR ratO v _ _ v0 ?_
  have a1 := ratO.mul_nonneg _ _ θ0 (to_sub ratR ratO _ _ h1)
  have a2 := ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ h2) q0
  have a3 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ δ0 q0) (to_sub ratR ratO _ _ h3)
  exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ a1 a2) a3) (by lib_ring)

section
variable (a b : Q) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) (a0 : ratO.le ratR.zero a) (b0 : ratO.le ratR.zero b) (dn j : Nat) (d e K0 M ε θ δ : Q)
  (hM : ratO.le ratR.zero M) (hK : Bd M K0) (T : T4 M ε (dn + j)) (hd : ratR.mul e d = ex (dn + j) K0) (θ0 : ratO.le ratR.zero θ) (δ0 : ratO.le ratR.zero δ)
  (hMa : ratO.le (KerPt.Ma a b L P K0) M) (hD : ratO.le (cN ratR dn) (KerPt.Ma a b L P K0)) (h2 : ratO.le (ratR.mul θ (ratR.add ratR.one (ratR.add ε ε))) (ratR.mul δ (cN ratR (2 ^ dn))))

include a0 b0 hK T hd θ0 δ0 hMa hD h2 in
/-- **the kernel at a large energy** -/
theorem big : ratO.le (ratR.mul θ (ex (dn + j) (ratR.add (KerPt.Ma a b L P K0) (ratR.neg (cN ratR dn)))))
    (ratR.mul δ (ratR.mul (ratR.mul e d) (ex (dn + j) (ratR.add (Mx (ratR.add a a) (ratR.add b b) L P) (Mx (ratR.add a a) (ratR.add b b) L P))))) := by
  have X0 := BoxNum.mx0 (ratR.add a a) (ratR.add b b) L P (nn_add ratR ratO _ _ a0 a0) (nn_add ratR ratO _ _ b0 b0)
  have X2 := nn_add ratR ratO _ _ X0 X0
  have d0 := CellPick.cn_nn dn
  have e := ma_e a b L P K0
  have bD : Bd M (cN ratR dn) := ⟨d0, ratO.le_trans _ _ _ hD hMa⟩
  have bX : Bd M (ratR.add (Mx (ratR.add a a) (ratR.add b b) L P) (Mx (ratR.add a a) (ratR.add b b) L P)) := ⟨X2, by
    refine ratO.le_trans _ _ _ (of_cert ratR ratO _ _ _ hK.1 ?_) hMa
    rw [e]
    generalize ratR.add (Mx (ratR.add a a) (ratR.add b b) L P) (Mx (ratR.add a a) (ratR.add b b) L P) = x
    lib_ring⟩
  have bA : Bd M (ratR.add (KerPt.Ma a b L P K0) (ratR.neg (cN ratR dn))) := ⟨to_sub ratR ratO _ _ hD, by
    refine ratO.le_trans _ _ _ (of_cert ratR ratO _ _ _ d0 ?_) hMa
    generalize KerPt.Ma a b L P K0 = x
    generalize cN ratR dn = y
    lib_ring⟩
  have t := T _ _ _ _ bA bD hK bX (R2aAbs.leq ratR ratO _ _ (by
    rw [e]
    generalize ratR.add (Mx (ratR.add a a) (ratR.add b b) L P) (Mx (ratR.add a a) (ratR.add b b) L P) = x
    generalize cN ratR dn = y
    lib_ring))
  have g := ratO.le_trans _ _ _ (ExpGain.ex_two dn) (ex_up dn _ d0 j)
  have v1 : ratO.le ratR.one (ex (dn + j) (cN ratR dn)) := StepVal.ex_ge _ _ d0
  have v0 : YMChain.Pos ratR ratO (ex (dn + j) (cN ratR dn)) := ⟨ex_nn _ _ d0, fun z => by
    rw [z] at v1
    exact HaarGenS.one_ne (ratO.le_antisymm _ _ v1 (GaussPos.one_nn ratR ratO))⟩
  rw [hd]
  exact alg θ _ _ _ _ δ _ _ θ0 (ratO.mul_nonneg _ _ (ex_nn _ _ hK.1) (ex_nn _ _ X2)) v0 δ0 t h2 g

variable (nl m : Nat) (s t : Nat → Nat) (n : Q) (k0 : Nat) (d0 : ratO.le ratR.zero d) (e0 : ratO.le ratR.zero e)
  (hθ : ∀ x y, ratO.le (Vp nl m a b s t L P k0 d e (dn + j) x y) (ratR.mul θ (ex (dn + j) (ratR.add (KerPt.Ma a b L P K0) (ratR.neg (E0 nl m a b n s t L P (tl m (fun i => i)) x y))))))
  (hz : ∀ x y : Cp nl m, ratO.le ratR.zero (ratR.add (KerPt.Ma a b L P K0) (ratR.neg (E0 nl m a b n s t L P (tl m (fun i => i)) x y)))) (hr : ratO.le (rb (k0 * 4)) δ)

include a0 b0 hK T hd θ0 δ0 hMa hD h2 d0 e0 hθ hz hr in
/-- **the size of what is cut** -/
theorem hu (x y : Cp nl m) : ratO.le (ratR.add (Vp nl m a b s t L P k0 d e (dn + j) x y) (ratR.neg (kc nl m a b n s t L P (cN ratR dn) (Vp nl m a b s t L P k0 d e (dn + j)) x y)))
    (ratR.mul δ (ratR.mul (ratR.mul e d) (ex (dn + j) (ratR.add (Mx (ratR.add a a) (ratR.add b b) L P) (Mx (ratR.add a a) (ratR.add b b) L P))))) := by
  have a2 := nn_add ratR ratO _ _ a0 a0
  have b2 := nn_add ratR ratO _ _ b0 b0
  have X0 := BoxNum.mx0 (ratR.add a a) (ratR.add b b) L P a2 b2
  have E0' := ex_nn (dn + j) _ (nn_add ratR ratO _ _ X0 X0)
  have ed := ratO.mul_nonneg _ _ e0 d0
  have V0 : ∀ x y : Cp nl m, ratO.le ratR.zero (Vp nl m a b s t L P k0 d e (dn + j) x y) := fun x y =>
    ratO.mul_nonneg _ _ ed (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (CutWt.fi_1 nl m k0 x.2).1 (CutWt.fi_1 nl m k0 y.2).1) (TrunStep.ve_nn nl _ _ L P a2 b2 (dn + j) _ _))
  refine CutWt.dif nl m a b n s t L P (cN ratR dn) (Vp nl m a b s t L P k0 d e (dn + j)) θ (KerPt.Ma a b L P K0) _ (dn + j) V0 θ0 (ratO.mul_nonneg _ _ δ0 (ratO.mul_nonneg _ _ ed E0')) hθ hz
    (big a b L P a0 b0 dn j d e K0 M ε θ δ hK T hd θ0 δ0 hMa hD h2) (fun x y h => ?_) x y
  refine ratO.le_trans _ _ _ (CutWt.tree nl m a b s t L P k0 d e (dn + j) a0 b0 ed _ (fun x y => (SlicePath.ve_bd nl _ _ L P a2 b2 (dn + j) x y).2) x y h) ?_
  refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ hr) (ratO.mul_nonneg _ _ ed E0')) ?_
  generalize ex (dn + j) (ratR.add (Mx (ratR.add a a) (ratR.add b b) L P) (Mx (ratR.add a a) (ratR.add b b) L P)) = x1
  generalize rb (k0 * 4) = x2
  lib_ring
end

end CutSize
#print axioms CutSize.ex_up
#print axioms CutSize.ma_e
#print axioms CutSize.alg
#print axioms CutSize.big
#print axioms CutSize.hu
