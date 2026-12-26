/-
  ym/WedgeLoss — T45, CL1-b3 step 4b, route (2): the loss is squared when the time is doubled, without eigenvalues.
  For a kernel A on a slice let wd A be the kernel on pairs of slices  h (A(x, y) A(x', y') − A(x, y') A(x', y)),  h = 1/2.
    wd_cmp   **wd A ∘ wd B = wd (A ∘ B)** (the formula of Cauchy and Binet)
    wd_kp    the powers of wd V are the wd of the powers of V
    wd_tr    tr (wd A) = h (z² − Z2),  z = tr A,  Z2 = ∬ A(x, y)²
    gap_sq   **2 (Z2² − Z4) ≤ (z² − Z2)²** for z, Z2, Z4 the traces at 2(n+1), 4(n+1), 8(n+1) steps
    loss_sq  if z² − Z2 ≤ ε Z2 then 2 (Z2² − Z4) ≤ ε² Z2²
  This is ym/SliceDbl.tr_dbl applied to pairs of slices.  ym/EffState has the same for finite lists of eigenvalues; here no eigenvalues are
  used.  Statements for the kernels at a fixed truncation.  Lean 4 core only, no axioms.
-/
import ym.GramCorr
import ym.ScaleStep

namespace WedgeLoss

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing HaarGenP HaarGenI SphPos IntPos LinkOut SlabInt SliceKer SliceFlux
open IntCS (lin ev_lin)
open GramCorr (int_l int_two2 pv Pd Zz Gp)

theorem ap3 : ∀ a b c : Cf, (a ++ b) ++ c = a ++ (b ++ c)
  | [], _, _ => rfl
  | x :: a, b, c => congrArg (List.cons x) (ap3 a b c)

theorem lnap : ∀ u c : Cf, (u ++ c).length = u.length + c.length
  | [], c => (Nat.zero_add _).symm
  | σ :: u, c => by
    show (u ++ c).length + 1 = u.length + 1 + c.length
    rw [lnap u c]
    lib_nat

theorem cat4 (x x' y y' : Cf) : cat [x ++ x', y ++ y'] = cat [x, x', y, y'] := by
  show (x ++ x') ++ ((y ++ y') ++ []) = x ++ (x' ++ (y ++ (y' ++ [])))
  rw [ap3 x x', ap3 y y']

/-- one half -/
def hf : Q := ClosedCyc.l 5000
theorem hf2 : ratR.add hf hf = ratR.one := ScaleStep.half
theorem hf_id (t : Q) : ratR.mul (ratR.add hf hf) t = t := by
  rw [hf2]
  exact ratR.one_mul t

section
variable (S : Nat)

/-- the kernel on pairs -/
def wd (A : MP) : MP := lin hf (ratR.neg hf) (mpMul (pk S 4 0 2 A) (pk S 4 1 3 A)) (mpMul (pk S 4 0 3 A) (pk S 4 1 2 A))

abbrev ev (A : MP) (x y : Cf) : Q := evC SU2.N A (cat [x, y])

theorem wd_val (A : MP) (x x' y y' : Cf) (hx : x.length = S) (hx' : x'.length = S) (hy : y.length = S) (hy' : y'.length = S) :
    evC SU2.N (wd S A) (cat [x ++ x', y ++ y']) =
      ratR.add (ratR.mul hf (ratR.mul (ev A x y) (ev A x' y'))) (ratR.mul (ratR.neg hf) (ratR.mul (ev A x y') (ev A x' y))) := by
  have b : Bk S [x, x', y, y'] := b4 hx hx' hy hy'
  have p02 := pk_val S [x, x', y, y'] 0 2 A b (show 0 < 4 by decide) (show 2 < 4 by decide) hx hy
  have p13 := pk_val S [x, x', y, y'] 1 3 A b (show 1 < 4 by decide) (show 3 < 4 by decide) hx' hy'
  have p03 := pk_val S [x, x', y, y'] 0 3 A b (show 0 < 4 by decide) (show 3 < 4 by decide) hx hy'
  have p12 := pk_val S [x, x', y, y'] 1 2 A b (show 1 < 4 by decide) (show 2 < 4 by decide) hx' hy
  rw [cat4]
  unfold wd
  rw [ev_lin, evC_mul SU2, evC_mul SU2]
  exact congr (congrArg _ (congrArg _ (congr (congrArg _ p02) p13))) (congrArg _ (congr (congrArg _ p03) p12))

theorem spl (c : Cf) (hc : c.length = S + S) (uc : UC c) : ∃ x x' : Cf, c = x ++ x' ∧ x.length = S ∧ x'.length = S ∧ UC x ∧ UC x' := split S S c hc uc

theorem wd_sym (A : MP) (hA : Sy S A) : Sy (S + S) (wd S A) := fun p q hp hq up uq => by
  obtain ⟨x, x', e, hx, hx', ux, ux'⟩ := spl S p hp up
  obtain ⟨y, y', e', hy, hy', uy, uy'⟩ := spl S q hq uq
  rw [e, e', wd_val S A x x' y y' hx hx' hy hy', wd_val S A y y' x x' hy hy' hx hx']
  unfold ev
  rw [hA y x hy hx uy ux, hA y' x' hy' hx' uy' ux', hA y x' hy hx' uy ux', hA y' x hy' hx uy' ux]
  generalize evC SU2.N A (cat [x, y]) = a1
  generalize evC SU2.N A (cat [x', y']) = a2
  generalize evC SU2.N A (cat [x', y]) = a3
  generalize evC SU2.N A (cat [x, y']) = a4
  lib_ring

/-- the integral over two blocks of a sum of four products -/
theorem ip4 (P a1 a2 a3 a4 b1 b2 b3 b4 : MP) (k1 k2 k3 k4 : Q)
    (h : ∀ z z' : Cf, z.length = S → z'.length = S → UC z → UC z' → evC SU2.N P (z ++ z') =
      ratR.add (ratR.add (ratR.mul k1 (ratR.mul (evC SU2.N a1 z) (evC SU2.N b1 z'))) (ratR.mul k2 (ratR.mul (evC SU2.N a2 z) (evC SU2.N b2 z'))))
        (ratR.add (ratR.mul k3 (ratR.mul (evC SU2.N a3 z) (evC SU2.N b3 z'))) (ratR.mul k4 (ratR.mul (evC SU2.N a4 z) (evC SU2.N b4 z'))))) :
    integN SU2 haarSU2 (S + S) P =
      ratR.add (ratR.add (ratR.mul k1 (ratR.mul (integN SU2 haarSU2 S a1) (integN SU2 haarSU2 S b1))) (ratR.mul k2 (ratR.mul (integN SU2 haarSU2 S a2) (integN SU2 haarSU2 S b2))))
        (ratR.add (ratR.mul k3 (ratR.mul (integN SU2 haarSU2 S a3) (integN SU2 haarSU2 S b3))) (ratR.mul k4 (ratR.mul (integN SU2 haarSU2 S a4) (integN SU2 haarSU2 S b4)))) := by
  rw [int_iL S S, int_eq S _ (lin ratR.one ratR.one (lin (ratR.mul k1 (integN SU2 haarSU2 S a1)) (ratR.mul k2 (integN SU2 haarSU2 S a2)) b1 b2)
    (lin (ratR.mul k3 (integN SU2 haarSU2 S a3)) (ratR.mul k4 (integN SU2 haarSU2 S a4)) b3 b4)) (fun z' hz' uz' => ?_), int_l, int_l, int_l]
  · generalize integN SU2 haarSU2 S a1 = i1
    generalize integN SU2 haarSU2 S a2 = i2
    generalize integN SU2 haarSU2 S a3 = i3
    generalize integN SU2 haarSU2 S a4 = i4
    generalize integN SU2 haarSU2 S b1 = j1
    generalize integN SU2 haarSU2 S b2 = j2
    generalize integN SU2 haarSU2 S b3 = j3
    generalize integN SU2 haarSU2 S b4 = j4
    lib_ring
  · rw [iL_fz, int_eq S _ (lin ratR.one ratR.one (lin (ratR.mul k1 (evC SU2.N b1 z')) (ratR.mul k2 (evC SU2.N b2 z')) a1 a2)
      (lin (ratR.mul k3 (evC SU2.N b3 z')) (ratR.mul k4 (evC SU2.N b4 z')) a3 a4)) (fun z hz uz => ?_), int_l, int_l, int_l, ev_lin, ev_lin, ev_lin]
    · generalize integN SU2 haarSU2 S a1 = i1
      generalize integN SU2 haarSU2 S a2 = i2
      generalize integN SU2 haarSU2 S a3 = i3
      generalize integN SU2 haarSU2 S a4 = i4
      generalize evC SU2.N b1 z' = j1
      generalize evC SU2.N b2 z' = j2
      generalize evC SU2.N b3 z' = j3
      generalize evC SU2.N b4 z' = j4
      lib_ring
    · rw [fz_val S z' z _ hz, h z z' hz hz' uz uz', ev_lin, ev_lin, ev_lin]
      generalize evC SU2.N a1 z = i1
      generalize evC SU2.N a2 z = i2
      generalize evC SU2.N a3 z = i3
      generalize evC SU2.N a4 z = i4
      generalize evC SU2.N b1 z' = j1
      generalize evC SU2.N b2 z' = j2
      generalize evC SU2.N b3 z' = j3
      generalize evC SU2.N b4 z' = j4
      lib_ring

/-- the integrand of the composition for fixed end points -/
def Fi (A B : MP) (x y : Cf) : MP := fz S (cat [x, y]) (mpMul (pk S 3 1 0 A) (pk S 3 0 2 B))

theorem fi_val (A B : MP) (x y z : Cf) (hx : x.length = S) (hy : y.length = S) (hz : z.length = S) : evC SU2.N (Fi S A B x y) z = ratR.mul (ev A x z) (ev B z y) :=
  (fz_val S (cat [x, y]) z _ hz).trans (cmp_in S A B z x y hz hx hy)

theorem fi_int (A B : MP) (x y : Cf) : integN SU2 haarSU2 S (Fi S A B x y) = ev (cmp S A B) x y := (iL_fz S _ (cat [x, y])).symm

/-- **the composition on pairs** -/
theorem wd_cmp (A B : MP) : VE (S + S) (cmp (S + S) (wd S A) (wd S B)) (wd S (cmp S A B)) := fun p q hp hq up uq => by
  obtain ⟨x, x', e, hx, hx', ux, ux'⟩ := spl S p hp up
  obtain ⟨y, y', e', hy, hy', uy, uy'⟩ := spl S q hq uq
  have k := ip4 S (Fi (S + S) (wd S A) (wd S B) p q) (Fi S A B x y) (Fi S A B x y') (Fi S A B x' y) (Fi S A B x' y')
    (Fi S A B x' y') (Fi S A B x' y) (Fi S A B x y') (Fi S A B x y)
    (ratR.mul hf hf) (ratR.neg (ratR.mul hf hf)) (ratR.neg (ratR.mul hf hf)) (ratR.mul hf hf) (fun z z' hz hz' uz uz' => by
      have lz : (z ++ z').length = S + S := by
        rw [lnap, hz, hz']
      rw [fi_val (S + S) _ _ p q (z ++ z') hp hq lz, fi_val S A B x y z hx hy hz, fi_val S A B x y' z hx hy' hz, fi_val S A B x' y z hx' hy hz, fi_val S A B x' y' z hx' hy' hz,
        fi_val S A B x' y' z' hx' hy' hz', fi_val S A B x' y z' hx' hy hz', fi_val S A B x y' z' hx hy' hz', fi_val S A B x y z' hx hy hz', e, e']
      have v1 := wd_val S A x x' z z' hx hx' hz hz'
      have v2 := wd_val S B z z' y y' hz hz' hy hy'
      refine (congr (congrArg _ v1) v2).trans ?_
      generalize ev A x z = a1
      generalize ev A x' z' = a2
      generalize ev A x z' = a3
      generalize ev A x' z = a4
      generalize ev B z y = b1
      generalize ev B z' y' = b2
      generalize ev B z y' = b3
      generalize ev B z' y = b4
      generalize hf = h
      lib_ring)
  rw [fi_int, fi_int, fi_int, fi_int, fi_int] at k
  refine k.trans ?_
  rw [e, e', wd_val S (cmp S A B) x x' y y' hx hx' hy hy']
  generalize ev (cmp S A B) x y = c1
  generalize ev (cmp S A B) x' y' = c2
  generalize ev (cmp S A B) x y' = c3
  generalize ev (cmp S A B) x' y = c4
  have r : ratR.mul hf (ratR.add (ratR.mul c1 c2) (ratR.neg (ratR.mul c3 c4))) =
      ratR.mul (ratR.add hf hf) (ratR.mul hf (ratR.add (ratR.mul c1 c2) (ratR.neg (ratR.mul c3 c4)))) := (hf_id _).symm
  refine Eq.trans ?_ (r.symm.trans ?_)
  · generalize hf = h
    lib_ring
  · generalize hf = h
    lib_ring

theorem wd_ext (A B : MP) (h : VE S A B) : VE (S + S) (wd S A) (wd S B) := fun p q hp hq up uq => by
  obtain ⟨x, x', e, hx, hx', ux, ux'⟩ := spl S p hp up
  obtain ⟨y, y', e', hy, hy', uy, uy'⟩ := spl S q hq uq
  rw [e, e', wd_val S A x x' y y' hx hx' hy hy', wd_val S B x x' y y' hx hx' hy hy']
  unfold ev
  rw [h x y hx hy ux uy, h x' y' hx' hy' ux' uy', h x y' hx hy' ux uy', h x' y hx' hy ux' uy]

/-- **the powers** -/
theorem wd_kp (V : MP) : ∀ n, VE (S + S) (kp (S + S) (wd S V) n) (wd S (kp S V n))
  | 0 => ve_refl _ _
  | n + 1 => fun p q hp hq up uq =>
    (cmp_ext (S + S) _ _ _ _ (ve_refl _ (wd S V)) (wd_kp V n) p q hp hq up uq).trans (wd_cmp S V (kp S V n) p q hp hq up uq)

/-- **the trace on pairs** -/
theorem wd_tr (A : MP) (hA : Sy S A) : tr (S + S) (wd S A) = ratR.mul hf (Gp S A) := by
  unfold tr
  rw [int_eq (S + S) _ (lin hf (ratR.neg hf) (Pd S A) (mpMul A A)) (fun c hc uc => ?_), int_l]
  · unfold Pd
    rw [int_two2]
    unfold Gp Zz
    generalize ratR.mul (tr S A) (tr S A) = x
    generalize integN SU2 haarSU2 (S + S) (mpMul A A) = y
    generalize hf = h
    lib_ring
  · obtain ⟨x, x', e, hx, hx', ux, ux'⟩ := spl S c hc uc
    have ec : x ++ x' = cat [x, x'] := by
      show x ++ x' = x ++ (x' ++ [])
      rw [apnil]
    rw [pk1 (S + S) (wd S A) c hc, e, wd_val S A x x' x x' hx hx' hx hx', ev_lin, ec]
    unfold Pd
    rw [evC_mul SU2, evC_mul SU2, (pv S A x x' hx hx').1, (pv S A x x' hx hx').2]
    unfold ev
    rw [hA x' x hx' hx ux' ux]
    generalize evC SU2.N A (cat [x, x]) = a1
    generalize evC SU2.N A (cat [x', x']) = a2
    generalize evC SU2.N A (cat [x, x']) = a3
    generalize hf = h
    show _ = ratR.add (ratR.mul h (ratR.mul a2 a1)) (ratR.mul (ratR.neg h) (ratR.mul a3 a3))
    lib_ring

/-- **the gap at twice the time is at most half the square of the gap** -/
theorem gap_sq (V : MP) (hV : Sy S V) (n : Nat) :
    ratO.le (ratR.add (Gp S (kp S V (n + n + 1 + (n + n + 1) + 1))) (Gp S (kp S V (n + n + 1 + (n + n + 1) + 1)))) (ratR.mul (Gp S (kp S V (n + n + 1))) (Gp S (kp S V (n + n + 1)))) := by
  have a := SliceDbl.tr_dbl (S + S) (wd S V) (wd_sym S V hV) n
  rw [tr_ext (S + S) _ _ (wd_kp S V (n + n + 1 + (n + n + 1) + 1)), tr_ext (S + S) _ _ (wd_kp S V (n + n + 1)), wd_tr S _ (kp_sym S V hV _), wd_tr S _ (kp_sym S V hV _)] at a
  have b := UVRec.to_sub ratR ratO _ _ a
  have two : ratO.le ratR.zero (ratR.add ratR.one ratR.one) := LimLe.two_pos.1
  have c := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ two two) b
  apply UVRec.of_sub ratR ratO
  refine ratO.le_trans _ _ _ c (R2aAbs.leq ratR ratO _ _ ?_)
  generalize Gp S (kp S V (n + n + 1 + (n + n + 1) + 1)) = y
  generalize Gp S (kp S V (n + n + 1)) = x
  have r : ratR.add (ratR.mul x x) (ratR.neg (ratR.add y y)) =
      ratR.add (ratR.mul (ratR.add hf hf) (ratR.mul (ratR.add hf hf) (ratR.mul x x))) (ratR.neg (ratR.mul (ratR.add hf hf) (ratR.add y y))) := by
    rw [hf_id, hf_id, hf_id]
  rw [r]
  generalize hf = h
  lib_ring

/-- **the loss is squared** -/
theorem loss_sq (V : MP) (hV : Sy S V) (n : Nat) (ε : Q)
    (h : ratO.le (Gp S (kp S V (n + n + 1))) (ratR.mul ε (Zz S (kp S V (n + n + 1))))) :
    ratO.le (ratR.add (Gp S (kp S V (n + n + 1 + (n + n + 1) + 1))) (Gp S (kp S V (n + n + 1 + (n + n + 1) + 1))))
      (ratR.mul (ratR.mul ε ε) (ratR.mul (tr S (kp S V (n + n + 1 + (n + n + 1) + 1))) (tr S (kp S V (n + n + 1 + (n + n + 1) + 1))))) := by
  rw [GramCorr.zz_tr S V hV n] at h
  have g0 := GramCorr.gp_nn S _ (GramCorr.gr_kp S V hV n)
  refine ratO.le_trans _ _ _ (gap_sq S V hV n) ?_
  have t0 := ratO.le_trans _ _ _ g0 h
  refine ratO.le_trans _ _ _ (GramCorr.mr _ _ _ h g0) (ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (ratR.mul_comm _ _)) (ratO.le_trans _ _ _ (GramCorr.mr _ _ _ h t0) (R2aAbs.leq ratR ratO _ _ ?_)))
  lib_ring

end

end WedgeLoss

#print axioms WedgeLoss.wd_val
#print axioms WedgeLoss.wd_sym
#print axioms WedgeLoss.ip4
#print axioms WedgeLoss.wd_cmp
#print axioms WedgeLoss.wd_kp
#print axioms WedgeLoss.wd_tr
#print axioms WedgeLoss.gap_sq
#print axioms WedgeLoss.loss_sq
