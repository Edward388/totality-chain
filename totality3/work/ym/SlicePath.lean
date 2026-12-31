/-
  ym/SlicePath — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 39): the moves of a slice, link by link along the
  rational path of ym/HalfPath.
  A configuration g of displacements is small when 4 (1 - w) ≤ t² (1 + w) at every link, w the real part.
    pth       the path at the parameter s, on all links
    pth0, pth1   it starts at 1 and ends at g when g is small
    two       **two points of the path satisfy TrunStep.Two with the size t and 2 τ ≥ t² (s - r)²**
    crude     **without a condition on the displacements, V(x,y)² ≤ K² V(x',y') V(x'',y'') for K ≥ E_N(2 M)**
    smb       the decision whether g is small
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.HalfPath

namespace SlicePath

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec TwistGap SheetSum RectStokes GaussSum CellLoss PlaqMove GroupMv SliceGp GaugeAct TrunStep HalfPath
open SU2Char (cN)

/-- small at one link -/
def S1 (t : Q) (g : H4 Q) : Prop := ratO.le (ratR.mul (cN ratR 4) (ratR.add ratR.one (ratR.neg g.w))) (ratR.mul (ratR.mul t t) (ratR.add ratR.one g.w))

theorem c4 (x : Q) : ratR.mul (cN ratR 4) x = ratR.add (ratR.add x x) (ratR.add x x) := by
  show ratR.mul (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.zero)))) x = _
  lib_ring

/-- a small displacement is not -1 -/
theorem s1_pos (t : Q) (g : H4 Q) (hg : qn ratR g = ratR.one) (h : S1 t g) : YMChain.Pos ratR ratO (ratR.add ratR.one g.w) := by
  obtain ⟨p, q⟩ := wb g hg
  refine ⟨p, fun e => ?_⟩
  unfold S1 at h
  rw [e, c4] at h
  have w : ratR.add ratR.one (ratR.neg g.w) = ratR.add ratR.one ratR.one := by
    refine Eq.trans (b := ratR.add (ratR.add ratR.one ratR.one) (ratR.neg (ratR.add ratR.one g.w))) (by lib_ring) ?_
    rw [e]
    lib_ring
  rw [w] at h
  have two : ratO.le ratR.one ratR.zero := by
    have o := nn_add ratR ratO _ _ one_nn one_nn
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ h) (nn_add ratR ratO _ _ o (nn_add ratR ratO _ _ o (nn_add ratR ratO _ _ o one_nn)))) (by lib_ring)
  exact LibRat.one_ne_zero (ratO.le_antisymm _ _ two one_nn)

/-- the half angle of a small displacement -/
theorem s1_m (t : Q) (g : H4 Q) (hg : qn ratR g = ratR.one) (h : S1 t g) : ratO.le (ratR.mul (cN ratR 4) (nr ratR (ha g))) (ratR.mul t t) := by
  have p := s1_pos t g hg h
  have e := ha_m g hg p
  unfold S1 at h
  rw [← e] at h
  apply VThetaLo.le_of_sub_nn ratR ratO
  apply B2Box.nn_cancel ratR ratO _ _ p
  refine ratO.le_trans _ _ _ (to_sub ratR ratO _ _ h) (R2aAbs.leq ratR ratO _ _ ?_)
  generalize nr ratR (ha g) = m
  generalize ratR.add ratR.one g.w = x
  generalize cN ratR 4 = c
  lib_ring

/-- the path at all links -/
def pth : (n : Nat) → Cf ratR n → Q → Cf ratR n
  | 0, _, _ => ()
  | n + 1, g, s => (⟨pt (ha g.1.1) s, pt_un _ s⟩, pth n g.2 s)

def Sm (t : Q) : (n : Nat) → Cf ratR n → Prop
  | 0, _ => True
  | n + 1, g => S1 t g.1.1 ∧ Sm t n g.2

theorem pth0 : ∀ (n : Nat) (g : Cf ratR n), pth n g ratR.zero = (cfG ratR n).on
  | 0, _ => rfl
  | n + 1, g => by
    show (_, pth n g.2 ratR.zero) = ((unG ratR).on, (cfG ratR n).on)
    rw [pth0 n g.2]
    exact congrArg (fun a => (a, (cfG ratR n).on)) (un_ext ratR _ _ (HalfPath.pt0 _))

/-- **the end of the path** -/
theorem pth1 (t : Q) : ∀ (n : Nat) (g : Cf ratR n), Sm t n g → pth n g ratR.one = g
  | 0, _, _ => rfl
  | n + 1, g, h => by
    show (_, pth n g.2 ratR.one) = (g.1, g.2)
    rw [pth1 t n g.2 h.2]
    exact congrArg (fun a => (a, g.2)) (un_ext ratR _ _ (HalfPath.pt1 g.1.1 g.1.2 (s1_pos t _ g.1.2 h.1)))

theorem dp_o (t : Q) : Dp ratR ratO t (qo ratR) := by
  refine ⟨qo1 ratR, ratO.le_trans _ _ _ ?_ (SphPos.sq0 t), ratO.le_trans _ _ _ ?_ (SphPos.sq0 t)⟩
  · refine R2aAbs.leq ratR ratO _ _ ?_
    show ratR.add ratR.one (ratR.neg ratR.one) = ratR.zero
    lib_ring
  · refine R2aAbs.leq ratR ratO _ _ ?_
    show ratR.add (ratR.add (ratR.mul ratR.zero ratR.zero) (ratR.mul ratR.zero ratR.zero)) (ratR.mul ratR.zero ratR.zero) = ratR.zero
    lib_ring

/-- what holds at each link -/
theorem lk (t τ s r : Q) (s0 : ratO.le ratR.zero s) (s1 : ratO.le s ratR.one) (r0 : ratO.le ratR.zero r) (r1 : ratO.le r ratR.one)
    (hτ : ratO.le (ratR.mul (ratR.mul t t) (ratR.mul (ratR.add s (ratR.neg r)) (ratR.add s (ratR.neg r)))) (ratR.add τ τ)) (τ0 : ratO.le ratR.zero τ) :
    ∀ (n : Nat) (g : Cf ratR n), Sm t n g → ∀ l, Dp ratR ratO t (vl ratR n (pth n g s) l) ∧ Dp ratR ratO t (vl ratR n (pth n g r) l) ∧
      qm ratR (vl ratR n (pth n g s) l) (qc ratR (vl ratR n (pth n g r) l)) = qm ratR (qc ratR (vl ratR n (pth n g r) l)) (vl ratR n (pth n g s) l) ∧
      ratO.le (ratR.add ratR.one (ratR.neg (qm ratR (vl ratR n (pth n g s) l) (qc ratR (vl ratR n (pth n g r) l))).w)) τ
  | 0, _, _, _ => by
    refine ⟨dp_o t, dp_o t, ?_, ?_⟩
    · show qm ratR (qo ratR) (qc ratR (qo ratR)) = qm ratR (qc ratR (qo ratR)) (qo ratR)
      rw [qc_o]
    · show ratO.le (ratR.add ratR.one (ratR.neg (qm ratR (qo ratR) (qc ratR (qo ratR))).w)) τ
      rw [qc_o, qm_one]
      refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) τ0
      show ratR.add ratR.one (ratR.neg ratR.one) = ratR.zero
      lib_ring
  | n + 1, g, h, 0 => by
    have m := s1_m t _ g.1.2 h.1
    refine ⟨pt_dp _ s t s0 s1 m, pt_dp _ r t r0 r1 m, pt_cm _ s r, ratO.le_trans _ _ _ (pt_ds _ s r) ?_⟩
    refine CurlMove.half ratR ratO _ _ (ratO.le_trans _ _ _ ?_ hτ)
    rw [c4] at m
    refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ m) (SphPos.sq0 (ratR.add s (ratR.neg r)))) ?_
    generalize nr ratR (ha g.1.1) = x
    lib_ring
  | n + 1, g, h, l + 1 => lk t τ s r s0 s1 r0 r1 hτ τ0 n g.2 h.2 l

/-- **two points of the path** -/
theorem two (n : Nat) (g : Cf ratR n) (t τ s r : Q) (h : Sm t n g) (s0 : ratO.le ratR.zero s) (s1 : ratO.le s ratR.one) (r0 : ratO.le ratR.zero r) (r1 : ratO.le r ratR.one)
    (hτ : ratO.le (ratR.mul (ratR.mul t t) (ratR.mul (ratR.add s (ratR.neg r)) (ratR.add s (ratR.neg r)))) (ratR.add τ τ)) (τ0 : ratO.le ratR.zero τ) :
    Two n t τ (pth n g s) (pth n g r) :=
  have k := lk t τ s r s0 s1 r0 r1 hτ τ0 n g h
  ⟨fun l => (k l).1, fun l => (k l).2.1, fun l => (k l).2.2.1, fun l => (k l).2.2.2⟩

/-! ## the decision -/

def s1b (t : Q) (g : H4 Q) : Bool := LibIVTRoot.sgnQ (ratR.add (ratR.mul (ratR.mul t t) (ratR.add ratR.one g.w)) (ratR.neg (ratR.mul (cN ratR 4) (ratR.add ratR.one (ratR.neg g.w)))))
theorem s1b_t (t : Q) (g : H4 Q) (h : s1b t g = true) : S1 t g := of_cert ratR ratO _ _ _ (of_nn _ (LibIVTRoot.sgnQ_t _ h)) rfl
theorem s1b_f (t : Q) (g : H4 Q) (h : s1b t g = false) : ratO.le (ratR.mul (ratR.mul t t) (ratR.add ratR.one g.w)) (ratR.mul (cN ratR 4) (ratR.add ratR.one (ratR.neg g.w))) :=
  of_cert ratR ratO _ _ _ (of_nn _ (LibIVTRoot.sgnQ_f _ h)) (by
    generalize ratR.mul (ratR.mul t t) (ratR.add ratR.one g.w) = a
    generalize ratR.mul (cN ratR 4) (ratR.add ratR.one (ratR.neg g.w)) = b
    lib_ring)

def smb (t : Q) : (n : Nat) → Cf ratR n → Bool
  | 0, _ => true
  | n + 1, g => cond (s1b t g.1.1) (smb t n g.2) false

theorem smb_t (t : Q) : ∀ (n : Nat) (g : Cf ratR n), smb t n g = true → Sm t n g
  | 0, _, _ => trivial
  | n + 1, g, h => by
    unfold smb at h
    cases e : s1b t g.1.1 with
    | true =>
      rw [e] at h
      exact ⟨s1b_t t _ e, smb_t t n g.2 h⟩
    | false =>
      rw [e] at h
      exact nomatch h

/-- the decision sees the real parts only -/
theorem smb_c (t : Q) : ∀ (n : Nat) (g h : Cf ratR n), (∀ l, l < n → (vl ratR n g l).w = (vl ratR n h l).w) → smb t n g = smb t n h
  | 0, _, _, _ => rfl
  | n + 1, g, h, e => by
    have a : g.1.1.w = h.1.1.w := e 0 (Nat.zero_lt_succ n)
    have b := smb_c t n g.2 h.2 (fun l hl => e (l + 1) (Nat.succ_lt_succ hl))
    unfold smb s1b
    rw [a, b]

/-! ## the crude bound -/

section
variable (n : Nat) (a b : Q) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) (a0 : ratO.le ratR.zero a) (b0 : ratO.le ratR.zero b) (N : Nat)

include a0 b0 in
/-- 1 ≤ V ≤ E_N(2 M) -/
theorem ve_bd (x y : Cf ratR n) : ratO.le ratR.one (Ve n a b L P N x y) ∧ ratO.le (Ve n a b L P N x y) (ExpGain.ex N (ratR.add (Mx a b L P) (Mx a b L P))) := by
  obtain ⟨p, q⟩ := ax_bd n a b L P a0 b0 x y
  have e : Ve n a b L P N x y = ExpGain.ex N (ratR.add (ax ratR a b L P n x y) (Mx a b L P)) := po_cof _ _ _
  rw [e]
  refine ⟨?_, ex_mo N _ _ p q⟩
  have k := ex_up _ p 0 N
  rw [Nat.zero_add] at k
  refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) k
  generalize ratR.add (ax ratR a b L P n x y) (Mx a b L P) = z
  show ratR.one = ratR.add ratR.zero (ratR.mul (ExpRat.cfQ 0) ratR.one)
  rw [show ExpRat.cfQ 0 = ratR.one from rfl]
  lib_ring

include a0 b0 in
/-- **the ratio of the values, without a condition** -/
theorem crude (κ : Q) (hκ : ratO.le (ExpGain.ex N (ratR.add (Mx a b L P) (Mx a b L P))) κ) (x y x' y' x'' y'' : Cf ratR n) :
    ratO.le (ratR.mul (Ve n a b L P N x y) (Ve n a b L P N x y)) (ratR.mul (ratR.mul κ κ) (ratR.mul (Ve n a b L P N x' y') (Ve n a b L P N x'' y''))) := by
  obtain ⟨p1, p2⟩ := ve_bd n a b L P a0 b0 N x y
  obtain ⟨q1, _⟩ := ve_bd n a b L P a0 b0 N x' y'
  obtain ⟨r1, _⟩ := ve_bd n a b L P a0 b0 N x'' y''
  have p3 := ratO.le_trans _ _ _ p2 hκ
  generalize Ve n a b L P N x y = u at *
  generalize Ve n a b L P N x' y' = v at *
  generalize Ve n a b L P N x'' y'' = w at *
  have u0 := ratO.le_trans _ _ _ one_nn p1
  have κ0 := ratO.le_trans _ _ _ u0 p3
  have a1 := ratO.mul_nonneg _ _ (nn_add ratR ratO _ _ κ0 u0) (to_sub ratR ratO _ _ p3)
  have a2 := nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ (ratO.le_trans _ _ _ one_nn r1) (to_sub ratR ratO _ _ q1)) (to_sub ratR ratO _ _ r1)
  exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ a1 (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ κ0 κ0) a2)) (by lib_ring)
end

end SlicePath

#print axioms SlicePath.pth0
#print axioms SlicePath.pth1
#print axioms SlicePath.two
#print axioms SlicePath.smb_t
#print axioms SlicePath.smb_c
#print axioms SlicePath.s1b_f
#print axioms SlicePath.ve_bd
#print axioms SlicePath.crude
