/-
  ym/BlockPick — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47f): the numbers in ym/BlockFib are chosen.
  A slice with T = 2 k + 2 steps; 2^λ is a bound of the kernel, S θ² the cost of a step for a displacement of scale θ.
    bern, up      1 + n w ≤ (1 + w)^n, and (1 + r)^n ≤ 1 + 2 n r when 2 n r ≤ 1
    ex_lin        the truncated exponential function at c ≤ 1 is at most 1 + 2 c
    pair          the same at one pair of values
    slice         **HolLoss.SliceFib with the constant 8 C₀ from BlockFib.OneHol with C₀ ≥ 1, when 2 T λ ≤ 2^e, 16 T 2^e S ≤ Q²,
                  8 T 2^e ≤ 2^d and M + 7 = 4 Q² 2^e**
  So M is a polynomial in T, λ and S; λ is of the order of the coupling times the number of links and plaquettes (an estimate).  The loss at
  one value of the holonomies (BlockFib.OneHol) stays open, and this is not Band0.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.BlockFib

namespace BlockPick

open LibRing hiding pw
open LibRat Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec SheetSum RectStokes GaussSum CellLoss PathShift PathMean CellPair GroupMv PairCube CubeMono PolyInv SliceGp PushProd LinkInv PolyMap PolyLoss
open TwistGap hiding cs
open GaugeAct TrunStep SliceLoss SliceEnd MoveLocal BlockMove BlockFib
open SU2Char (cN)
open HolLoss (SliceFib)
open HolMove (kk)
open CellPick (pkM)
open SemiConv (pw tri pw_nn pw_ad pw_mu)

/-! ## powers -/

def tw : Q := ratR.add ratR.one ratR.one

theorem le1 (x : Q) (h : ratO.le ratR.zero x) : ratO.le ratR.one (ratR.add ratR.one x) := of_cert ratR ratO _ _ _ h (by lib_ring)
theorem tw1 : ratO.le ratR.one tw := le1 _ one_nn
theorem nn1 (x : Q) (h : ratO.le ratR.one x) : ratO.le ratR.zero x := ratO.le_trans _ _ _ one_nn h

theorem kk_pw (x : Q) : ∀ n, kk ratR x n = pw ratR x (n + 1)
  | 0 => by
    show x = ratR.mul x ratR.one
    lib_ring
  | n + 1 => by
    show ratR.mul x (kk ratR x n) = ratR.mul x (pw ratR x (n + 1))
    rw [kk_pw x n]
theorem kk2 (x : Q) (n : Nat) : ratR.mul (kk ratR x n) (kk ratR x n) = pw ratR x (n + 1 + (n + 1)) := by
  rw [kk_pw]
  exact (pw_ad ratR x (n + 1) (n + 1)).symm
theorem pw_pw (x : Q) (a : Nat) : ∀ b, pw ratR (pw ratR x a) b = pw ratR x (a * b)
  | 0 => rfl
  | b + 1 => by
    show ratR.mul (pw ratR x a) (pw ratR (pw ratR x a) b) = pw ratR x (a * b + a)
    rw [pw_pw x a b, pw_ad, ratR.mul_comm]
theorem pw_o : ∀ n, pw ratR ratR.one n = ratR.one
  | 0 => rfl
  | n + 1 => (ratR.one_mul _).trans (pw_o n)
theorem pw_b (x y : Q) (x0 : ratO.le ratR.zero x) (h : ratO.le x y) : ∀ n, ratO.le (pw ratR x n) (pw ratR y n)
  | 0 => ratO.le_refl _
  | n + 1 => PlaqMove.mul_sq ratR ratO _ _ _ _ x0 (pw_nn ratR ratO one_nn y (ratO.le_trans _ _ _ x0 h) n) h (pw_b x y x0 h n)
theorem pw_e (x : Q) (x1 : ratO.le ratR.one x) (a b : Nat) (h : a ≤ b) : ratO.le (pw ratR x a) (pw ratR x b) := by
  induction h with
  | refl => exact ratO.le_refl _
  | @step m' _ ih =>
    refine ratO.le_trans _ _ _ ih (of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ x1) (pw_nn ratR ratO one_nn x (nn1 x x1) m')) ?_)
    show ratR.add (ratR.mul x (pw ratR x m')) (ratR.neg (pw ratR x m')) = _
    generalize pw ratR x m' = p
    lib_ring
theorem hp (y : Q) : ∀ n, HaarChi.pw y n = pw ratR y n
  | 0 => rfl
  | n + 1 => congrArg (ratR.mul y) (hp y n)

theorem bern (w : Q) (w0 : ratO.le ratR.zero w) : ∀ n, ratO.le (ratR.add ratR.one (ratR.mul (cN ratR n) w)) (pw ratR (ratR.add ratR.one w) n)
  | 0 => R2aAbs.leq ratR ratO _ _ (by
    show ratR.add ratR.one (ratR.mul ratR.zero w) = ratR.one
    lib_ring)
  | n + 1 => by
    have a := ratO.mul_nonneg _ _ (nn1 _ (le1 w w0)) (to_sub ratR ratO _ _ (bern w w0 n))
    have b := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ w0 w0) (B2Box.cN_nn ratR ratO one_nn n)
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ a b) ?_
    show ratR.add (ratR.mul (ratR.add ratR.one w) (pw ratR (ratR.add ratR.one w) n)) (ratR.neg (ratR.add ratR.one (ratR.mul (ratR.add ratR.one (cN ratR n)) w))) = _
    generalize pw ratR (ratR.add ratR.one w) n = p
    generalize cN ratR n = c
    lib_ring

theorem up (r : Q) (r0 : ratO.le ratR.zero r) : ∀ n, ratO.le (ratR.mul (cN ratR n) (ratR.add r r)) ratR.one →
    ratO.le (pw ratR (ratR.add ratR.one r) n) (ratR.add ratR.one (ratR.mul (cN ratR n) (ratR.add r r)))
  | 0, _ => R2aAbs.leq ratR ratO _ _ (by
    show ratR.one = ratR.add ratR.one (ratR.mul ratR.zero (ratR.add r r))
    lib_ring)
  | n + 1, h => by
    have h0 : ratO.le (ratR.mul (cN ratR n) (ratR.add r r)) ratR.one := by
      refine ratO.le_trans _ _ _ (of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ r0 r0) ?_) h
      show ratR.add (ratR.mul (ratR.add ratR.one (cN ratR n)) (ratR.add r r)) _ = _
      generalize cN ratR n = c
      lib_ring
    have a := ratO.mul_nonneg _ _ (nn1 _ (le1 r r0)) (to_sub ratR ratO _ _ (up r r0 n h0))
    have b := ratO.mul_nonneg _ _ r0 (to_sub ratR ratO _ _ h0)
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ a b) ?_
    show ratR.add (ratR.add ratR.one (ratR.mul (ratR.add ratR.one (cN ratR n)) (ratR.add r r))) (ratR.neg (ratR.mul (ratR.add ratR.one r) (pw ratR (ratR.add ratR.one r) n))) = _
    generalize pw ratR (ratR.add ratR.one r) n = p
    generalize cN ratR n = c
    lib_ring

theorem tri2 : ∀ m, tri m + tri m ≤ m * m
  | 0 => Nat.le_refl 0
  | m + 1 => by
    have e1 : tri (m + 1) + tri (m + 1) = (tri m + tri m) + (m + m) := by
      show m + tri m + (m + tri m) = _
      lib_nat
    have e2 : (m + 1) * (m + 1) = m * m + (m + m) + 1 := by lib_nat
    rw [e1, e2]
    exact Nat.le_succ_of_le (Nat.add_le_add_right (tri2 m) _)

/-! ## numbers -/

theorem cN1 (n : Nat) (h : 0 < n) : ratO.le ratR.one (cN ratR n) := by
  cases n with
  | zero => exact nomatch h
  | succ n => exact le1 _ (B2Box.cN_nn ratR ratO one_nn n)
theorem inv (n : Nat) (h : 0 < n) : ∃ v, ratO.le ratR.zero v ∧ ratR.mul (cN ratR n) v = ratR.one := by
  have p := HomPos.pos_ge _ (cN1 n h)
  exact ⟨invQ (cN ratR n), (SphPos.inv_pos _ p).1, mul_invQ _ p.2⟩
theorem c4 : cN ratR 4 = ratR.mul tw tw := by
  show ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.zero))) = ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)
  lib_ring

/-- the truncated exponential function near 0 -/
theorem ex_lin (c : Q) (c0 : ratO.le ratR.zero c) (c1 : ratO.le c ratR.one) (J : Nat) : ratO.le (ExpGain.ex (1 + J) c) (ratR.add ratR.one (ratR.add c c)) := by
  have f1 : ExpRat.cfQ 1 = ratR.one := by
    have a := ExpGain.cf_succ 0
    have o : cN ratR (0 + 1) = ratR.one := SU2CharExp.cN_one ratR
    rw [o] at a
    exact (ratR.one_mul _).symm.trans a
  have h : ratO.le (ratR.add c c) (cN ratR (1 + 1)) := of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ c1) (to_sub ratR ratO _ _ c1)) (by
    show ratR.add (ratR.add ratR.one (ratR.add ratR.one ratR.zero)) (ratR.neg (ratR.add c c)) = _
    lib_ring)
  have t := ExpGain.ex_tail_aux c c0 1 h J
  have n := ExpGain.tk_nn c c0 (1 + J)
  have e1 : ExpGain.ex 1 c = ratR.add ratR.one c := by
    show ratR.add (ratR.add ratR.zero (ratR.mul ratR.one ratR.one)) (ratR.mul (ExpRat.cfQ 1) (ratR.mul ratR.one c)) = _
    rw [f1]
    lib_ring
  have e2 : ExpGain.tk c 1 = c := by
    show ratR.mul (ExpRat.cfQ 1) (ratR.mul ratR.one c) = c
    rw [f1]
    lib_ring
  rw [e1, e2] at t
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ t) n) ?_
  generalize ExpGain.ex (1 + J) c = x
  generalize ExpGain.tk c (1 + J) = y
  lib_ring

/-- the condition of ym/MoveLocal on the factor of a step -/
theorem step_c (d J : Nat) (c r : Q) (c0 : ratO.le ratR.zero c) (r1 : ratO.le r ratR.one) (h8 : ratO.le (ratR.mul (ratR.mul (ratR.mul tw tw) tw) c) r)
    (hd : ratO.le (ratR.mul tw tw) (ratR.mul r (cN ratR (2 ^ d)))) :
    ratO.le (ratR.mul (cN ratR (2 ^ d + 1)) (ExpGain.ex (1 + J) c)) (ratR.mul (cN ratR (2 ^ d)) (ratR.add ratR.one r)) := by
  have A0 := B2Box.cN_nn ratR ratO one_nn (2 ^ d)
  have t0 := nn1 _ tw1
  have c8 : ratO.le c (ratR.mul (ratR.mul (ratR.mul tw tw) tw) c) := of_cert ratR ratO _ _ (ratR.mul (ratR.add ratR.one (ratR.mul tw (ratR.add ratR.one tw))) c)
    (ratO.mul_nonneg _ _ (nn1 _ (le1 _ (ratO.mul_nonneg _ _ t0 (nn1 _ (le1 _ t0))))) c0) (by
      unfold tw
      lib_ring)
  have c1 := ratO.le_trans _ _ _ c8 (ratO.le_trans _ _ _ h8 r1)
  have x := ex_lin c c0 c1 J
  refine B3Box.cancelN ratR ratO (ratR.mul tw tw) _ _ (HomPos.pos_ge _ (BlockEnds.mul1 _ _ tw1 tw1)) ?_
  have s1 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ t0 t0) (nn1 _ (le1 _ A0))) (to_sub ratR ratO _ _ x)
  have s2 := ratO.mul_nonneg _ _ A0 (to_sub ratR ratO _ _ h8)
  have s3 := ratO.mul_nonneg _ _ (nn1 _ (le1 _ t0)) (to_sub ratR ratO _ _ hd)
  have s4 := nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ r1) (to_sub ratR ratO _ _ h8)) (nn1 _ (le1 _ (ratO.mul_nonneg _ _ t0 (nn1 _ (le1 _ t0)))))
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ s1 s2) (nn_add ratR ratO _ _ s3 s4)) ?_
  show ratR.add _ (ratR.neg (ratR.mul (ratR.mul tw tw) (ratR.mul (ratR.add ratR.one (cN ratR (2 ^ d))) (ExpGain.ex (1 + J) c)))) = _
  generalize cN ratR (2 ^ d) = A
  generalize ExpGain.ex (1 + J) c = X
  unfold tw
  lib_ring

/-- the weight at a distance 1/Q -/
theorem far_c (Q' m M : Nat) (θ : Q) (eθ : ratR.mul (cN ratR Q') θ = ratR.one) (hM : M + 7 = 4 * (Q' * Q') * m) :
    ∃ q η, ratO.le ratR.zero q ∧ ratR.mul (ratR.add (cN ratR 4) (ratR.mul θ θ)) q = cN ratR 16 ∧ ratO.le ratR.zero η ∧
      ratO.le (ratR.mul (HaarChi.pw q (M + 7)) (pkM 0)) (ratR.mul η (pkM (M + 7))) ∧ ratO.le (ratR.mul η (pw ratR tw m)) ratR.one := by
  have t0 := nn1 _ tw1
  have u0 := SphPos.sq0 θ
  obtain ⟨g, g0, eg⟩ := inv 4 (by decide)
  have p : YMChain.Pos ratR ratO (ratR.add (cN ratR 4) (ratR.mul θ θ)) := by
    refine HomPos.pos_ge _ (ratO.le_trans _ _ _ (cN1 4 (by decide)) (of_cert ratR ratO _ _ _ u0 ?_))
    generalize cN ratR 4 = z
    lib_ring
  obtain ⟨i, i0, ei⟩ : ∃ i, ratO.le ratR.zero i ∧ ratR.mul (ratR.add (cN ratR 4) (ratR.mul θ θ)) i = ratR.one := ⟨_, (SphPos.inv_pos _ p).1, mul_invQ _ p.2⟩
  have f0 := B2Box.cN_nn ratR ratO one_nn 4
  have y0 := ratO.mul_nonneg _ _ f0 i0
  have ey : ratR.mul (ratR.mul (cN ratR 4) i) (ratR.add ratR.one (ratR.mul (ratR.mul θ θ) g)) = ratR.one := by
    refine Eq.trans ?_ ei
    generalize cN ratR 4 = z at *
    have e : ratR.mul (ratR.mul z i) (ratR.add ratR.one (ratR.mul (ratR.mul θ θ) g)) = ratR.add (ratR.mul z i) (ratR.mul (ratR.mul z g) (ratR.mul (ratR.mul θ θ) i)) := by lib_ring
    rw [e, eg]
    lib_ring
  have w0 := ratO.mul_nonneg _ _ u0 g0
  have jw : ratR.mul (cN ratR (4 * (Q' * Q'))) (ratR.mul (ratR.mul θ θ) g) = ratR.one := by
    rw [SU2CharExp.cN_mul ratR, SU2CharExp.cN_mul ratR]
    generalize cN ratR 4 = z at *
    generalize cN ratR Q' = b at *
    have e : ratR.mul (ratR.mul z (ratR.mul b b)) (ratR.mul (ratR.mul θ θ) g) = ratR.mul (ratR.mul z g) (ratR.mul (ratR.mul b θ) (ratR.mul b θ)) := by lib_ring
    rw [e, eg, eθ]
    lib_ring
  have B := bern _ w0 (4 * (Q' * Q'))
  rw [jw] at B
  have yp := pw_nn ratR ratO one_nn _ y0 (4 * (Q' * Q'))
  have h2 : ratO.le (ratR.mul (pw ratR (ratR.mul (cN ratR 4) i) (4 * (Q' * Q'))) tw) ratR.one := by
    refine ratO.le_trans _ _ _ (ExpProdTail.mul_le_l ratR ratO _ yp B) (R2aAbs.leq ratR ratO _ _ ?_)
    rw [← pw_mu, ey, pw_o]
  refine ⟨ratR.mul (cN ratR 4) (ratR.mul (cN ratR 4) i), pw ratR (ratR.mul (cN ratR 4) i) (M + 7), ratO.mul_nonneg _ _ f0 y0, ?_, pw_nn ratR ratO one_nn _ y0 _, ?_, ?_⟩
  · rw [show (16 : Nat) = 4 * 4 from rfl, SU2CharExp.cN_mul ratR 4 4]
    generalize cN ratR 4 = z at *
    refine Eq.trans ?_ (ratR.one_mul _)
    rw [← ei]
    lib_ring
  · have ep : ∀ n, CellPick.p4 n = ratR.mul (pw ratR (cN ratR 4) n) (CellPick.p4 0) := fun n => by
      induction n with
      | zero => exact (ratR.one_mul _).symm
      | succ n ih =>
        show ratR.mul (ratR.add HaarChi.two HaarChi.two) (CellPick.p4 n) = ratR.mul (ratR.mul (cN ratR 4) (pw ratR (cN ratR 4) n)) (CellPick.p4 0)
        have t4 : ratR.add HaarChi.two HaarChi.two = cN ratR 4 := by
          show ratR.add (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one) = ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.zero)))
          lib_ring
        rw [ih, t4, ratR.mul_assoc]
    refine R2aAbs.leq ratR ratO _ _ ?_
    unfold pkM
    rw [hp, pw_mu, ep (M + 7)]
    generalize pw ratR (cN ratR 4) (M + 7) = x1
    generalize pw ratR (ratR.mul (cN ratR 4) i) (M + 7) = x2
    generalize CellPick.p4 0 = x3
    generalize ratR.mul (ChiConv.nn 2) (ChiConv.nn 2) = x4
    lib_ring
  · rw [hM, ← pw_pw, ← pw_mu]
    exact ratO.le_trans _ _ _ (pw_b _ _ (ratO.mul_nonneg _ _ yp t0) h2 m) (R2aAbs.leq ratR ratO _ _ (pw_o m))

theorem ir1 (T : Nat) : ratO.le ratR.zero (ir T) ∧ ratO.le (ir T) ratR.one := by
  have i0 : ratO.le ratR.zero (ir T) := CellPick.iv0 T
  have e : ratR.mul (ChiConv.nn T) (ir T) = ratR.one := CellPick.iv_e T
  have s : ratO.le ratR.one (ChiConv.nn T) := ConjAvg.sN T
  refine ⟨i0, of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ s) i0) ?_⟩
  generalize ir T = x at *
  generalize ChiConv.nn T = y at *
  have z : ratR.mul (ratR.add y (ratR.neg ratR.one)) x = ratR.add (ratR.mul y x) (ratR.neg x) := by lib_ring
  rw [z, e]

theorem tau (θ : Q) (T : Nat) : ratO.le (ratR.mul (ratR.mul θ θ) (ratR.mul (ir T) (ir T))) (ratR.add (ratR.mul θ θ) (ratR.mul θ θ)) := by
  obtain ⟨i0, i1⟩ := ir1 T
  have u0 := SphPos.sq0 θ
  have a := PlaqMove.mul_sq ratR ratO _ _ _ _ i0 one_nn i1 i1
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ u0 (to_sub ratR ratO _ _ a)) u0) ?_
  generalize ir T = x
  lib_ring

/-- the cost of a step is S θ² -/
def Sc (a b : Q) (x y : Nat) : Q := ratR.add (ratR.mul a (ratR.mul (cN ratR x) tw)) (ratR.mul b (ratR.mul (cN ratR y) (ratR.mul (cN ratR 20) tw)))

section
variable (v n j m : Nat) (s t : Nat → Nat) (a b : Q) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) (hL : ∀ l, l ∈ L → l < n + j + m) (hP : ∀ p, p ∈ P → Cl (n + j + m) s t p)
  (a0 : ratO.le ratR.zero a) (b0 : ratO.le ratR.zero b) (N d : Nat) (hN : ratO.le (ratR.mul (cN ratR 8) (Mx a b L P)) (cN ratR (N + 1)))
variable (w1 : Un ratR → Q) (l1 : List (Un ratR)) (w0 : ∀ u, ratO.le ratR.zero (w1 u)) (w11 : sm ratR w1 l1 = ratR.one)
  (E : Nat) (hq : ∀ f, Pd E f → Ri ratR (unG ratR) w1 l1 f ∧ Li ratR (unG ratR) w1 l1 f)
variable (k : Nat) (hE : 12 * dgr a b L P (N + d) ≤ E) (hE' : (n + j + m) * (dgr a b L P (N + d) * 2) ≤ E)
variable (lam e Q' M : Nat) (hlam : ratO.le (ExpGain.ex (N + d) (ratR.add (Mx a b L P) (Mx a b L P))) (pw ratR tw lam))
  (he : lam * (k + k + 1 + 1 + (k + k + 1 + 1)) ≤ 2 ^ e) (he1 : 2 ≤ 2 ^ e) (hd1 : 0 < d) (hd : 8 * ((k + k + 1 + 1) * 2 ^ e) ≤ 2 ^ d) (hQ1 : 0 < Q')
  (hQ : ratO.le (ratR.mul (cN ratR (16 * ((k + k + 1 + 1) * 2 ^ e))) (Sc a b (ct (rk m j) L) (ct (rp (rk m j)) P))) (cN ratR (Q' * Q')))
  (hM : M + 7 = 4 * (Q' * Q') * 2 ^ e)

include hL hP a0 b0 hN w0 w11 hq hE hE' hlam he he1 hd1 hd hQ1 hQ hM in
/-- **the condition on the blocks at one pair of values, with explicit numbers** -/
theorem pair (C0 : Q) (hC0 : ratO.le ratR.one C0) (x x' : Cf ratR j)
    (F1 : ratO.le (ratR.mul (tb v n j m s t a b L P N d w1 l1 k x) (tb v n j m s t a b L P N d w1 l1 k x)) (ratR.mul C0 (hb v n j m s t a b L P N d w1 l1 k x x)))
    (F2 : ratO.le (ratR.mul (tb v n j m s t a b L P N d w1 l1 k x') (tb v n j m s t a b L P N d w1 l1 k x')) (ratR.mul C0 (hb v n j m s t a b L P N d w1 l1 k x' x'))) :
    ratO.le (ratR.mul (FarWeight.B M j 0 ((cfG ratR j).mu x ((cfG ratR j).iv x'))) (ratR.mul (tb v n j m s t a b L P N d w1 l1 k x) (tb v n j m s t a b L P N d w1 l1 k x')))
    (ratR.mul (ratR.mul (ratR.mul C0 (ratR.mul (ratR.mul tw tw) tw)) (CellMean.pk (pkM (M + 7)) j)) (hb v n j m s t a b L P N d w1 l1 k x x')) := by
  have t0 := nn1 _ tw1
  have n0 : 0 < (k + k + 1 + 1) * 2 ^ e := Nat.mul_pos (Nat.zero_lt_succ _) (Nat.le_trans (by decide) he1)
  obtain ⟨θ, θ0, eθ⟩ := inv Q' hQ1
  have θ1 : θ ≠ ratR.zero := fun z => one_ne_zero (by
    rw [z] at eθ
    refine eθ.symm.trans ?_
    generalize cN ratR Q' = y
    lib_ring)
  obtain ⟨q, η, q0, hq4, η0, hη, hf⟩ := far_c Q' (2 ^ e) M θ eθ hM
  obtain ⟨z, z0, ez⟩ := inv _ n0
  obtain ⟨h, h0, eh⟩ := inv 2 (by decide)
  have eh' : ratR.mul tw h = ratR.one := by
    refine Eq.trans ?_ eh
    show ratR.mul (ratR.add ratR.one ratR.one) h = ratR.mul (ratR.add ratR.one (ratR.add ratR.one ratR.zero)) h
    lib_ring
  -- r = 1/(2 T m)
  have r0 := ratO.mul_nonneg _ _ z0 h0
  have er : ratR.mul (cN ratR ((k + k + 1 + 1) * 2 ^ e)) (ratR.add (ratR.mul z h) (ratR.mul z h)) = ratR.one := by
    generalize cN ratR ((k + k + 1 + 1) * 2 ^ e) = y at *
    have o : ratR.mul y (ratR.add (ratR.mul z h) (ratR.mul z h)) = ratR.mul (ratR.mul y z) (ratR.mul (ratR.add ratR.one ratR.one) h) := by lib_ring
    rw [o, ez]
    show ratR.mul ratR.one (ratR.mul tw h) = _
    rw [eh']
    exact ratR.one_mul _
  generalize ratR.mul z h = r at *
  have r1 : ratO.le r ratR.one := by
    have g := ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ (cN1 _ n0)) (nn_add ratR ratO _ _ r0 r0)
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ g r0) ?_
    generalize cN ratR ((k + k + 1 + 1) * 2 ^ e) = y at *
    have z : ratR.add (ratR.mul (ratR.add y (ratR.neg ratR.one)) (ratR.add r r)) r = ratR.add (ratR.mul y (ratR.add r r)) (ratR.neg r) := by lib_ring
    rw [z, er]
  have κ1 := le1 r r0
  have up1 : ratO.le (pw ratR (ratR.add ratR.one r) ((k + k + 1 + 1) * 2 ^ e)) tw := by
    have g := up r r0 _ (R2aAbs.leq ratR ratO _ _ er)
    rw [er] at g
    exact g
  -- the cost
  have u0 := SphPos.sq0 θ
  have S0 : ratO.le ratR.zero (Sc a b (ct (rk m j) L) (ct (rp (rk m j)) P)) := nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ a0 (ratO.mul_nonneg _ _ (B2Box.cN_nn ratR ratO one_nn _) t0))
    (ratO.mul_nonneg _ _ b0 (ratO.mul_nonneg _ _ (B2Box.cN_nn ratR ratO one_nn _) (ratO.mul_nonneg _ _ (B2Box.cN_nn ratR ratO one_nn _) t0)))
  have ec : FlatStep.cs ratR a b (ratR.mul θ θ) θ (ct (rk m j) L) (ct (rp (rk m j)) P) = ratR.mul (Sc a b (ct (rk m j) L) (ct (rp (rk m j)) P)) (ratR.mul θ θ) := by
    unfold FlatStep.cs Sc tw
    generalize cN ratR (ct (rk m j) L) = y1
    generalize cN ratR (ct (rp (rk m j)) P) = y2
    generalize cN ratR 20 = y3
    lib_ring
  have c0 := ratO.mul_nonneg _ _ S0 u0
  have c8 : ratO.le (ratR.mul (ratR.mul (ratR.mul tw tw) tw) (ratR.mul (Sc a b (ct (rk m j) L) (ct (rp (rk m j)) P)) (ratR.mul θ θ))) r := by
    have g := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ r0 u0) (to_sub ratR ratO _ _ hQ)
    refine of_cert ratR ratO _ _ _ g ?_
    rw [SU2CharExp.cN_mul ratR 16, SU2CharExp.cN_mul ratR Q' Q', show (16 : Nat) = 4 * 4 from rfl, SU2CharExp.cN_mul ratR 4 4, c4]
    generalize Sc a b (ct (rk m j) L) (ct (rp (rk m j)) P) = S at *
    generalize cN ratR ((k + k + 1 + 1) * 2 ^ e) = y at *
    generalize cN ratR Q' = z at *
    have g1 : ratR.mul (ratR.mul r (ratR.mul θ θ)) (ratR.add (ratR.mul z z) (ratR.neg (ratR.mul (ratR.mul (ratR.mul (ratR.mul tw tw) (ratR.mul tw tw)) y) S))) =
        ratR.add (ratR.mul r (ratR.mul (ratR.mul z θ) (ratR.mul z θ))) (ratR.neg (ratR.mul (ratR.mul (ratR.mul (ratR.mul tw tw) tw) (ratR.mul S (ratR.mul θ θ))) (ratR.mul y (ratR.add r r)))) := by
      unfold tw
      lib_ring
    rw [g1, eθ, er]
    generalize ratR.mul (ratR.mul (ratR.mul tw tw) tw) (ratR.mul S (ratR.mul θ θ)) = o
    lib_ring
  have d4 : ratO.le (ratR.mul tw tw) (ratR.mul r (cN ratR (2 ^ d))) := by
    have g := ratO.mul_nonneg _ _ r0 (to_sub ratR ratO _ _ (GaussMom.cN_mono ratR ratO one_nn _ _ hd))
    refine of_cert ratR ratO _ _ _ g ?_
    rw [SU2CharExp.cN_mul ratR 8, show (8 : Nat) = 4 * 2 from rfl, SU2CharExp.cN_mul ratR 4 2, c4, show cN ratR 2 = tw from (by
      show ratR.add ratR.one (ratR.add ratR.one ratR.zero) = ratR.add ratR.one ratR.one
      lib_ring)]
    generalize cN ratR (2 ^ d) = A
    generalize cN ratR ((k + k + 1 + 1) * 2 ^ e) = y at *
    have g1 : ratR.mul r (ratR.add A (ratR.neg (ratR.mul (ratR.mul (ratR.mul tw tw) tw) y))) = ratR.add (ratR.mul r A) (ratR.neg (ratR.mul (ratR.mul tw tw) (ratR.mul y (ratR.add r r)))) := by
      unfold tw
      lib_ring
    rw [g1, er]
    generalize ratR.mul tw tw = o
    lib_ring
  have hκ : ratO.le (ratR.mul (cN ratR (2 ^ d + 1)) (ExpGain.ex (N + d + (N + d)) (ratR.mul (Sc a b (ct (rk m j) L) (ct (rp (rk m j)) P)) (ratR.mul θ θ)))) (ratR.mul (cN ratR (2 ^ d)) (ratR.add ratR.one r)) := by
    have eJ : ∃ J, N + d + (N + d) = 1 + J := by
      cases d with
      | zero => exact nomatch hd1
      | succ d' => exact ⟨N + d' + (N + (d' + 1)), by lib_nat⟩
    obtain ⟨J, eJ⟩ := eJ
    rw [eJ]
    exact step_c d J _ r c0 r1 c8 d4
  -- the powers
  have K1 : ratO.le ratR.one (pw ratR tw lam) := ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (pw_o lam).symm) (pw_b _ _ one_nn tw1 lam)
  have kK : ratO.le (ratR.mul (kk ratR (pw ratR tw lam) (k + k + 1)) (kk ratR (pw ratR tw lam) (k + k + 1))) (pw ratR tw (2 ^ e)) := by
    rw [kk2, pw_pw]
    exact pw_e tw tw1 _ _ he
  have kK0 : ratO.le ratR.zero (ratR.mul (kk ratR (pw ratR tw lam) (k + k + 1)) (kk ratR (pw ratR tw lam) (k + k + 1))) := by
    rw [kk2]
    exact pw_nn ratR ratO one_nn _ (nn1 _ K1) _
  have κ0 := nn1 _ κ1
  have hρ : ratO.le (ratR.mul (pw ratR (ratR.mul (kk ratR (ratR.add ratR.one r) (k + k + 1)) (kk ratR (ratR.add ratR.one r) (k + k + 1))) (tri (2 ^ e)))
      (ratR.mul (kk ratR (pw ratR tw lam) (k + k + 1)) (kk ratR (pw ratR tw lam) (k + k + 1)))) (pw ratR (ratR.mul tw tw) (2 ^ e)) := by
    have g : ratO.le (pw ratR (ratR.mul (kk ratR (ratR.add ratR.one r) (k + k + 1)) (kk ratR (ratR.add ratR.one r) (k + k + 1))) (tri (2 ^ e))) (pw ratR tw (2 ^ e)) := by
      rw [kk2, pw_pw]
      have en : (k + k + 1 + 1 + (k + k + 1 + 1)) * tri (2 ^ e) = (k + k + 1 + 1) * (tri (2 ^ e) + tri (2 ^ e)) := by
        generalize k + k + 1 + 1 = T
        generalize tri (2 ^ e) = z
        lib_nat
      have en' : (k + k + 1 + 1) * (2 ^ e * 2 ^ e) = (k + k + 1 + 1) * 2 ^ e * 2 ^ e := by
        generalize k + k + 1 + 1 = T
        generalize 2 ^ e = z
        lib_nat
      rw [en]
      refine ratO.le_trans _ _ _ (pw_e _ κ1 _ _ (Nat.le_trans (Nat.mul_le_mul_left _ (tri2 (2 ^ e))) (Nat.le_of_eq en'))) ?_
      rw [← pw_pw]
      exact pw_b _ _ (pw_nn ratR ratO one_nn _ κ0 _) up1 _
    rw [pw_mu ratR tw tw]
    exact PlaqMove.mul_sq ratR ratO _ _ _ _ (pw_nn ratR ratO one_nn _ (by
      rw [kk2]
      exact pw_nn ratR ratO one_nn _ κ0 _) _) (pw_nn ratR ratO one_nn _ t0 _) g kK
  have near : ratO.le (ratR.mul C0 (ratR.mul (ratR.mul tw tw) (ratR.mul (kk ratR (ratR.add ratR.one r) (k + k + 1)) (kk ratR (ratR.add ratR.one r) (k + k + 1))))) (ratR.mul C0 (ratR.mul (ratR.mul tw tw) tw)) := by
    refine ExpProdTail.mul_le_l ratR ratO _ (nn1 _ hC0) (ExpProdTail.mul_le_l ratR ratO _ (ratO.mul_nonneg _ _ t0 t0) ?_)
    rw [kk2]
    refine ratO.le_trans _ _ _ (pw_e _ κ1 _ _ ?_) up1
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.mul_le_mul_left (k + k + 1 + 1) he1)
    generalize k + k + 1 + 1 = T
    lib_nat
  have far : ratO.le (ratR.mul η (ratR.mul (kk ratR (pw ratR tw lam) (k + k + 1)) (kk ratR (pw ratR tw lam) (k + k + 1)))) (ratR.mul C0 (ratR.mul (ratR.mul tw tw) tw)) :=
    ratO.le_trans _ _ _ (ExpProdTail.mul_le_l ratR ratO _ η0 kK) (ratO.le_trans _ _ _ hf (BlockEnds.mul1 _ _ hC0 (BlockEnds.mul1 _ _ (BlockEnds.mul1 _ _ tw1 tw1) tw1)))
  have leC := R2aAbs.leq ratR ratO _ _ ec
  exact BlockFib.pair v n j m s t a b L P hL hP a0 b0 N d hN w1 l1 w0 w11 E hq k hE hE' (pw ratR tw lam) hlam θ (ratR.mul θ θ) (ratR.mul θ θ) _ _ (ratR.add ratR.one r)
    θ0 θ1 u0 u0 c0 c0 (tau θ _) (tau θ _) leC leC hκ hκ κ0 (ratR.mul tw tw) (ratO.mul_nonneg _ _ t0 t0) e hρ M q η q0 hq4 η0 hη C0 _ (nn1 _ hC0) x x' F1 F2 near far

include hL hP a0 b0 hN w0 w11 hq hE hE' hlam he he1 hd1 hd hQ1 hQ hM in
/-- **the condition on the blocks with explicit numbers** -/
theorem slice (C0 : Q) (hC0 : ratO.le ratR.one C0) (F : OneHol v n j m s t a b L P N d w1 l1 k C0) :
    SliceFib v n j m s t a b L P (N + d) w1 l1 k M (ratR.mul C0 (ratR.mul (ratR.mul tw tw) tw)) := fun x x' =>
  pair v n j m s t a b L P hL hP a0 b0 N d hN w1 l1 w0 w11 E hq k hE hE' lam e Q' M hlam he he1 hd1 hd hQ1 hQ hM C0 hC0 x x' (F x) (F x')
end

end BlockPick

#print axioms BlockPick.bern
#print axioms BlockPick.up
#print axioms BlockPick.ex_lin
#print axioms BlockPick.step_c
#print axioms BlockPick.far_c
#print axioms BlockPick.pair
#print axioms BlockPick.slice
