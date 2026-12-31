/-
  ym/TimeCut — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d4, part 3): the gauge transformations far from the
  constant rotations have a small weight.
    ax_tc     the action at a pair with a large time part, the counterpart of SliceCut.ax_cut
    ve_tc     **if a T₂ ≥ 2 (d + 1), where T₂ = Σ 2 (1 − re) over the time plaquettes, then 2^d V(x, y) is at most the bound of the kernel**
    gauge     **for two points of the chart, every gauge transformation h and a r² ≥ 2 (d + 1): either 2^d V(emb z, h emb z') is at most the
              bound of the kernel, or every h_i = k_i h_m with |k_i − 1| ≤ k r for m ≤ i + k**
  So the average over h is, up to 2^(−d) times the bound of the kernel, an average over the transformations near the constant rotations.  The
  bound of the kernel is not compared with the kernel itself here.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.GaugeNear
import ym.SliceCut

namespace TimeCut

open YMChain UVRec GaussSum CellLoss PathShift CubeMono LargeCut
open SU2Char (cN)
open HolMove (kk kk_nn)
open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec SheetSum RectStokes GaussSum CellLoss PathShift PathMean CellPair GroupMv PairCube CubeMono PolyInv SliceGp PushProd LinkInv PolyMap PolyLoss
open TwistGap hiding cs
open GaugeAct TrunStep SliceLoss SliceEnd BlockFib
open FlatStep (pl)
open SU2Char (cN)
open FlatLoss (join)
open HolMove (kk)
open LargeCut (ws tr sq)
open TrunStep (wb smb ax_bd)
open SliceTree (sL tL Lb Pb)
open KerChart (emb)

/-- twice the time part of a pair -/
def tt (n : Nat) (L : List Nat) (x y : Cf ratR n) : Q :=
  sm ratR (fun l => ratR.add (ratR.add ratR.one (ratR.neg (StepCost.S ratR (vl ratR n x l) (vl ratR n y l)))) (ratR.add ratR.one (ratR.neg (StepCost.S ratR (vl ratR n x l) (vl ratR n y l))))) L

theorem two_g {A : Type} (f : A → Q) : ∀ P : List A,
    sm ratR (fun p => ratR.add (ratR.add ratR.one (ratR.neg (f p))) (ratR.add ratR.one (ratR.neg (f p)))) P =
      ratR.add (ratR.add (cN ratR P.length) (ratR.neg (sm ratR f P))) (ratR.add (cN ratR P.length) (ratR.neg (sm ratR f P)))
  | [] => by
    show ratR.zero = ratR.add (ratR.add ratR.zero (ratR.neg ratR.zero)) (ratR.add ratR.zero (ratR.neg ratR.zero))
    lib_ring
  | p :: P => by
    show ratR.add (ratR.add (ratR.add ratR.one (ratR.neg (f p))) (ratR.add ratR.one (ratR.neg (f p)))) (sm ratR _ P) =
      ratR.add (ratR.add (ratR.add ratR.one (cN ratR P.length)) (ratR.neg (ratR.add (f p) (sm ratR f P)))) (ratR.add (ratR.add ratR.one (cN ratR P.length)) (ratR.neg (ratR.add (f p) (sm ratR f P))))
    rw [two_g f P]
    generalize sm ratR f P = g
    generalize cN ratR P.length = n
    lib_ring

section
variable (n : Nat) (a b : Q) (P : List (Nat × Nat × Nat × Nat)) (L : List Nat) (a0 : ratO.le ratR.zero a) (b0 : ratO.le ratR.zero b) (N d : Nat)
  (hN : ratO.le (ratR.mul (cN ratR 8) (Mx a b L P)) (cN ratR (N + 1)))

include a0 b0 in
/-- the action at a pair with a large time part -/
theorem ax_tc (x y : Cf ratR n) (h : ratO.le (ratR.add (cN ratR (d + 1)) (cN ratR (d + 1))) (ratR.mul a (tt n L x y))) :
    ratO.le (ratR.add (ratR.add (ax ratR a b L P n x y) (Mx a b L P)) (cN ratR (d + 1))) (ratR.add (Mx a b L P) (Mx a b L P)) := by
  have ux := vl_un ratR n
  have uq : ∀ z : H4 Q, qn ratR z = ratR.one → qn ratR (qc ratR z) = ratR.one := fun z h => (RectStokes.qn_qc ratR z).trans h
  have um := RectStokes.un_mul ratR
  obtain ⟨_, v1⟩ := TrunStep.smb (pl ratR (vl ratR n x)) (fun p => wb _ (um _ _ (um _ _ (um _ _ (ux x _) (ux x _)) (uq _ (ux x _))) (uq _ (ux x _)))) P
  obtain ⟨_, v2⟩ := TrunStep.smb (pl ratR (vl ratR n y)) (fun p => wb _ (um _ _ (um _ _ (um _ _ (ux y _) (ux y _)) (uq _ (ux y _))) (uq _ (ux y _)))) P
  have e : ax ratR a b L P n x y = ratR.add (ratR.mul a (sm ratR (fun l => StepCost.S ratR (vl ratR n x l) (vl ratR n y l)) L)) (ratR.mul b (ratR.add (sm ratR (pl ratR (vl ratR n x)) P) (sm ratR (pl ratR (vl ratR n y)) P))) := rfl
  have e2 : tt n L x y = _ := two_g (fun l => StepCost.S ratR (vl ratR n x l) (vl ratR n y l)) L
  rw [e2] at h
  rw [e]
  unfold Mx
  generalize sm ratR (fun l => StepCost.S ratR (vl ratR n x l) (vl ratR n y l)) L = s1 at *
  generalize sm ratR (pl ratR (vl ratR n x)) P = s2 at *
  generalize sm ratR (pl ratR (vl ratR n y)) P = s3 at *
  generalize cN ratR L.length = z1 at *
  generalize cN ratR P.length = z2 at *
  generalize cN ratR (d + 1) = z3 at *
  have h' : ratO.le z3 (ratR.mul a (ratR.add z1 (ratR.neg s1))) := CurlMove.half ratR ratO _ _ (ratO.le_trans _ _ _ h (R2aAbs.leq ratR ratO _ _ (by lib_ring)))
  exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ b0 v1) (ratO.mul_nonneg _ _ b0 v2)) (to_sub ratR ratO _ _ h')) (by lib_ring)

include a0 b0 hN in
/-- **the kernel at a pair with a large time part** -/
theorem ve_tc (x y : Cf ratR n) (h : ratO.le (ratR.add (cN ratR (d + 1)) (cN ratR (d + 1))) (ratR.mul a (tt n L x y))) :
    ratO.le (ratR.mul (cN ratR (2 ^ d)) (Ve n a b L P (N + (d + 1)) x y)) (ExpGain.ex (N + (d + 1)) (ratR.add (Mx a b L P) (Mx a b L P))) := by
  have c := ax_tc n a b P L a0 b0 d x y h
  obtain ⟨p, q⟩ := ax_bd n a b L P a0 b0 x y
  rw [TruncGo.ve_e]
  have c0 := B2Box.cN_nn ratR ratO one_nn (d + 1)
  have M2 := ratO.le_trans _ _ _ p q
  have hX : ratO.le (ratR.add (ratR.add (ax ratR a b L P n x y) (Mx a b L P)) (ratR.add (ax ratR a b L P n x y) (Mx a b L P))) (cN ratR (N + 1)) := by
    refine ratO.le_trans _ _ _ ?_ hN
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ q) (to_sub ratR ratO _ _ q)) (nn_add ratR ratO _ _ M2 M2)) ?_
    show ratR.add (ratR.mul (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.zero)))))))) (Mx a b L P)) _ = _
    generalize Mx a b L P = u
    generalize ax ratR a b L P n x y = v
    lib_ring
  exact ratO.le_trans _ _ _ (ExpGain.ex_gain _ p N d hX) (ex_mo _ _ _ (nn_add ratR ratO _ _ p c0) c)
end

/-- **a gauge transformation is near a constant rotation or has a small weight** -/
theorem gauge (q m : Nat) (hV : (BoxKer.cu (q + 1)).1 * (BoxKer.cu (q + 1)).2.1 * (BoxKer.cu (q + 1)).2.2 = m + 1) (a b : Q) (P : List (Nat × Nat × Nat × Nat))
    (a0 : ratO.le ratR.zero a) (b0 : ratO.le ratR.zero b) (N d : Nat) (hN : ratO.le (ratR.mul (cN ratR 8) (Mx a b (Lb (BoxKer.cu (q + 1)) m) P)) (cN ratR (N + 1)))
    (r : Q) (r0 : ratO.le ratR.zero r) (hr : ratO.le (ratR.add (cN ratR (d + 1)) (cN ratR (d + 1))) (ratR.mul a (ratR.mul r r))) (z z' : Cf ratR 3 × Cf ratR (m + m)) (h : Cf ratR (m + 1)) :
    ratO.le (ratR.mul (cN ratR (2 ^ d)) (Ve (m + m + 3 + m) a b (Lb (BoxKer.cu (q + 1)) m) P (N + (d + 1)) (emb q m z)
        (ga (m + 1) (m + m + 3 + m) (sL (BoxKer.cu (q + 1)) m) (tL (BoxKer.cu (q + 1)) m) h (emb q m z'))))
      (ExpGain.ex (N + (d + 1)) (ratR.add (Mx a b (Lb (BoxKer.cu (q + 1)) m) P) (Mx a b (Lb (BoxKer.cu (q + 1)) m) P))) ∨
    ∀ k i, i ≤ m → m ≤ i + k → CurlMove.Sm ratR ratO (ratR.mul (cN ratR k) r) (qm ratR (vl ratR (m + 1) h i) (qc ratR (vl ratR (m + 1) h m))) ∧
      qm ratR (qm ratR (vl ratR (m + 1) h i) (qc ratR (vl ratR (m + 1) h m))) (vl ratR (m + 1) h m) = vl ratR (m + 1) h i := by
  cases ratO.le_total (GaugeNear.T2 q m (m + 1) (sL (BoxKer.cu (q + 1)) m) (tL (BoxKer.cu (q + 1)) m) (Lb (BoxKer.cu (q + 1)) m) z z' h) (ratR.mul r r) with
  | inl g => exact Or.inr (fun k i hi hk => GaugeNear.box q m hV z z' h r r0 g k i hi hk)
  | inr g => exact Or.inl (ve_tc (m + m + 3 + m) a b P _ a0 b0 N d hN _ _ (ratO.le_trans _ _ _ hr (ExpProdTail.mul_le_l ratR ratO a a0 g)))

end TimeCut
#print axioms TimeCut.two_g
#print axioms TimeCut.ax_tc
#print axioms TimeCut.ve_tc
#print axioms TimeCut.gauge
