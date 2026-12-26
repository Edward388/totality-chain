/-
  ym/CorrTr — T45, CL3, connected correlations, step 12c, first part: the bound of ym/RepBd in terms of traces only.
  z n is the trace of n + 1 steps, W and X are insertions on m + 1 and m' + 1 steps, with 2 p + 2 and 2 r + 2 free steps between them.
    corr_tr    **|N z − T1 T2| ≤ (z(a)² − z(2a)) z(2s) + (z(b)² − z(2b)) z(2s')** in numbers of steps, with a = 2 p + 2, b = 2 r + 2 and
               s = n − a, s' = n − b for the period n
    nk_w, nk_x, nk_u   the traces with one insertion or none in the form of ym/ObsBox
    ratioK     for a nonnegative log-convex sequence z(i + k) z(j) ≤ z(i) z(j + k) for i ≤ j
  No power is left, so no root has to be taken in the limit.  Kernel level, at a fixed truncation.  Lean 4 core only, no axioms.
-/
import ym.RepBd
import ym.CorrAny

namespace CorrTr

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing HaarGenP HaarGenI SphPos IntPos LinkOut SlabInt SliceKer SliceFlux
open RadMom (ab ab_add)
open GramCorr (Gp mr)
open OpPow (Dom sqk)
open StepPair (tr_cyc hf_nn)
open WedgeLoss (hf hf2)
open ObsRefl (ve_tr ve_sm)
open RepKer
open RepBd

theorem ab_sq (x y : Q) (hy : ratO.le ratR.zero y) (h : ratO.le (ratR.mul x x) (ratR.mul y y)) : ab ratR ratO x y :=
  ⟨CorrAny.of_sq x y hy h, CorrAny.of_sq (ratR.neg x) y hy (ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (by lib_ring)) h)⟩

/-- the root of the bound at the first power -/
theorem root (x h G t : Q) (hh : ratO.le ratR.zero h) (hG : ratO.le ratR.zero G) (ht : ratO.le ratR.zero t)
    (q : ratO.le (ratR.mul x x) (ratR.mul (ratR.mul (ratR.mul h G) (ratR.mul h G)) (ratR.mul t t))) : ab ratR ratO x (ratR.mul h (ratR.mul G t)) :=
  ab_sq _ _ (ratO.mul_nonneg _ _ hh (ratO.mul_nonneg _ _ hG ht)) (ratO.le_trans _ _ _ q (R2aAbs.leq ratR ratO _ _ (by lib_ring)))

/-- twice the sum of two halves -/
theorem twice (a b A B h : Q) (e : ratR.add h h = ratR.one) (ha : ab ratR ratO a (ratR.mul h A)) (hb : ab ratR ratO b (ratR.mul h B)) :
    ab ratR ratO (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add a b)) (ratR.add A B) := by
  have s := ab_add ratR ratO _ _ _ _ ha hb
  have t := ab_add ratR ratO _ _ _ _ s s
  have e1 : ratR.add (ratR.add a b) (ratR.add a b) = ratR.mul (ratR.add ratR.one ratR.one) (ratR.add a b) := by lib_ring
  have e2 : ratR.add (ratR.add (ratR.mul h A) (ratR.mul h B)) (ratR.add (ratR.mul h A) (ratR.mul h B)) = ratR.add A B := by
    refine Eq.trans (b := ratR.mul (ratR.add h h) (ratR.add A B)) (by lib_ring) ?_
    rw [e]
    exact ratR.one_mul _
  rw [e1, e2] at t
  exact t

/-! ## log-convex sequences -/

section
variable (z : Nat → Q) (h0 : ∀ i, ratO.le ratR.zero (z i)) (hc : ∀ i, ratO.le (ratR.mul (z (i + 1)) (z (i + 1))) (ratR.mul (z i) (z (i + 2))))
include h0 hc

theorem ratio1 (i : Nat) : ∀ d, ratO.le (ratR.mul (z (i + 1)) (z (i + d))) (ratR.mul (z i) (z (i + d + 1)))
  | 0 => R2aAbs.leq ratR ratO _ _ (ratR.mul_comm _ _)
  | d + 1 => by
    have ih := ratio1 i d
    have cv := hc (i + d)
    have x0 := h0 (i + d)
    have y0 := h0 (i + d + 1)
    have w0 := h0 i
    have v0 := h0 (i + d + 2)
    show ratO.le (ratR.mul (z (i + 1)) (z (i + d + 1))) (ratR.mul (z i) (z (i + d + 2)))
    generalize z (i + d) = x at *
    generalize z (i + d + 1) = y at *
    generalize z (i + d + 2) = v at *
    generalize z i = w at *
    generalize z (i + 1) = u at *
    cases HaarGenS.q_dec x with
    | inl e =>
      have y1 : ratO.le y ratR.zero := CorrAny.of_sq y ratR.zero (ratO.le_refl _) (ratO.le_trans _ _ _ cv (R2aAbs.leq ratR ratO _ _ (by
        rw [e]
        lib_ring)))
      have ye : y = ratR.zero := ratO.le_antisymm _ _ y1 y0
      refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ ratR.zero ?_) (ratO.mul_nonneg _ _ w0 v0)
      rw [ye]
      lib_ring
    | inr hn =>
      apply UVRec.of_sub ratR ratO
      apply B2Box.nn_cancel ratR ratO x _ ⟨x0, hn⟩
      have a := UVRec.to_sub ratR ratO _ _ (mr _ _ _ ih y0)
      have b := UVRec.to_sub ratR ratO _ _ (LimLe.le_mulr _ _ _ w0 cv)
      refine ratO.le_trans _ _ _ (LimLe.add_nn _ _ a b) (R2aAbs.leq ratR ratO _ _ ?_)
      lib_ring

theorem down (u : Nat) : ∀ s v, u + s ≤ v → ratO.le (ratR.mul (z (u + s)) (z v)) (ratR.mul (z u) (z (v + s)))
  | 0, _, _ => ratO.le_refl _
  | s + 1, v, h => by
    obtain ⟨e, he⟩ := LibNatSub.le_ex h
    have hv : v = u + s + (e + 1) := by
      rw [he]
      lib_nat
    have a := ratio1 z h0 hc (u + s) (e + 1)
    rw [← hv] at a
    have b := down u s (v + 1) (by
      rw [hv]
      exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _))
    rw [show v + 1 + s = v + (s + 1) by lib_nat] at b
    exact ratO.le_trans _ _ _ a b

/-- **moving k steps from the smaller to the larger index** -/
theorem ratioK (i d k : Nat) : ratO.le (ratR.mul (z (i + k)) (z (i + d))) (ratR.mul (z i) (z (i + d + k))) := by
  cases Nat.le_total (i + k) (i + d) with
  | inl a => exact down z h0 hc i k (i + d) a
  | inr a =>
    have b := down z h0 hc i d (i + k) a
    rw [show i + k + d = i + d + k by lib_nat] at b
    exact ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (ratR.mul_comm _ _)) b

end

/-! ## the traces -/

section
variable (S : Nat) (V : MP)

abbrev zt (n : Nat) : Q := tr S (kp S V n)

theorem nk_ext (P P' R R' W X : MP) (h : VE S P P') (k : VE S R R') : tr S (Nk S P R W X) = tr S (Nk S P' R' W X) :=
  tr_ext S _ _ (cmp_ext S _ _ _ _ (cmp_ext S _ _ _ _ (ve_refl S W) h) (cmp_ext S _ _ _ _ (ve_refl S X) k))

theorem kk (a b : Nat) : VE S (cmp S (kp S V a) (kp S V b)) (kp S V (a + b + 1)) := ve_sm S _ _ (kp_add S V b a)

/-- the insertion W alone -/
theorem nk_w (W : MP) (p' r' m' : Nat) : tr S (Nk S (kp S V p') (kp S V r') W (kp S V m')) = tr S (cmp S W (kp S V (p' + (m' + r' + 1) + 1))) :=
  tr_ext S _ _ (ve_tr S _ _ _ (assoc S W _ _) (cmp_ext S _ _ _ _ (ve_refl S W) (ve_tr S _ _ _ (cmp_ext S _ _ _ _ (ve_refl S _) (kk S V m' r')) (kk S V p' (m' + r' + 1)))))

/-- the insertion X alone -/
theorem nk_x (X : MP) (p' r' m : Nat) : tr S (Nk S (kp S V p') (kp S V r') (kp S V m) X) = tr S (cmp S X (kp S V (r' + (m + p' + 1) + 1))) :=
  (tr_cyc S _ _).trans (tr_ext S _ _ (ve_tr S _ _ _ (assoc S X _ _) (cmp_ext S _ _ _ _ (ve_refl S X) (ve_tr S _ _ _ (cmp_ext S _ _ _ _ (ve_refl S _) (kk S V m p')) (kk S V r' (m + p' + 1))))))

/-- no insertion -/
theorem nk_u (p' r' m m' : Nat) : tr S (Nk S (kp S V p') (kp S V r') (kp S V m) (kp S V m')) = zt S V (m + p' + 1 + (m' + r' + 1) + 1) :=
  tr_ext S _ _ (ve_tr S _ _ _ (cmp_ext S _ _ _ _ (kk S V m p') (kk S V m' r')) (kk S V _ _))

variable (hV : Sy S V)
include hV

/-- z(a)² − z(2a) for a = 2 p + 2 steps -/
def Gz (p : Nat) : Q := ratR.add (ratR.mul (zt S V (p + p + 1)) (zt S V (p + p + 1))) (ratR.neg (zt S V (p + p + 1 + (p + p + 1) + 1)))

theorem gp_z (p : Nat) : Gp S (cmp S (kp S V p) (kp S V p)) = Gz S V p := by
  have a := kk S V p p
  have s : Sy S (cmp S (kp S V p) (kp S V p)) := OpPow.cmp_sy S _ (kp_sym S V hV p)
  have e : GramCorr.Zz S (cmp S (kp S V p) (kp S V p)) = zt S V (p + p + 1 + (p + p + 1) + 1) :=
    (tr_cmp S _ _ s).symm.trans (tr_ext S _ _ (ve_tr S _ _ _ (cmp_ext S _ _ _ _ a a) (kk S V _ _)))
  unfold Gp Gz
  rw [e, tr_ext S _ _ a]

theorem gz_nn (p : Nat) : ratO.le ratR.zero (Gz S V p) := UVRec.to_sub ratR ratO _ _ (SliceDbl.tr_dbl S V hV p)

theorem zt_nn (n : Nat) : ratO.le ratR.zero (zt S V (n + n + 1)) := GramCorr.tr_nn S _ (GramCorr.gr_kp S V hV n)

/-- **the traces at even numbers of steps**: z(a + c) z(n) ≤ z(a) z(n + c) for n ≥ a -/
theorem zt_conv (i d k : Nat) : ratO.le (ratR.mul (zt S V (i + k + (i + k) + 1)) (zt S V (i + d + (i + d) + 1))) (ratR.mul (zt S V (i + i + 1)) (zt S V (i + d + k + (i + d + k) + 1))) :=
  ratioK (fun i => zt S V (i + i + 1)) (zt_nn S V hV) (fun i => by
    have q := log_conv S V hV i (i + 2)
    rw [show i + (i + 2) + 1 = i + 1 + (i + 1) + 1 by lib_nat] at q
    exact q) i d k

variable (hD : Dom S V V)
include hD

/-- **the connected correlation in terms of traces** -/
theorem corr_tr (W X : MP) (m m' p r : Nat) (hW : Dom S W (kp S V m)) (hX : Dom S X (kp S V m')) (g1 g2 : Nat) (e1 : g1 = m' + (r + r + 1) + 1 + m + 1) (e2 : g2 = m + (p + p + 1 + m' + 1) + 1) :
    ab ratR ratO (ratR.add (ratR.mul (tr S (Nk S (kp S V (p + p + 1)) (kp S V (r + r + 1)) W X)) (zt S V (m + (p + p + 1) + 1 + (m' + (r + r + 1) + 1) + 1)))
        (ratR.neg (ratR.mul (tr S (cmp S X (kp S V (r + r + 1 + (m + (p + p + 1) + 1) + 1)))) (tr S (cmp S W (kp S V (p + p + 1 + (m' + (r + r + 1) + 1) + 1)))))))
      (ratR.add (ratR.mul (Gz S V p) (zt S V (g1 + g1 + 1))) (ratR.mul (Gz S V r) (zt S V (g2 + g2 + 1)))) := by
  have b := corr_bd S V hV hD W X m m' p r hW hX 0
  have i := corr_id S W (kp S V m) (cmp S (kp S V p) (kp S V p)) X (kp S V m') (cmp S (kp S V r) (kp S V r))
  rw [gp_z S V hV p, gp_z S V hV r, ← e1, ← e2] at b
  have s : ∀ g, tr S (sqk S (kp S V g) (0 + 1)) = zt S V (g + g + 1) := fun g => tr_ext S _ _ (kk S V g g)
  rw [s, s] at b
  have x1 := root (E1 S W (kp S V m) (cmp S (kp S V p) (kp S V p)) X (kp S V m') (cmp S (kp S V r) (kp S V r))) _ _ _ hf_nn (gz_nn S V hV p) (zt_nn S V hV g1) b.1
  have x2 := root (E2 S W (kp S V m) (cmp S (kp S V p) (kp S V p)) X (kp S V m') (cmp S (kp S V r) (kp S V r))) _ _ _ hf_nn (gz_nn S V hV r) (zt_nn S V hV g2) b.2
  have t := twice _ _ _ _ hf hf2 x1 x2
  rw [← i] at t
  have n := fun W X => nk_ext S _ _ _ _ W X (kk S V p p) (kk S V r r)
  rw [n, n, n, n, nk_u, nk_x, nk_w] at t
  exact t

end

end CorrTr

#print axioms CorrTr.ratioK
#print axioms CorrTr.zt_conv
#print axioms CorrTr.nk_x
#print axioms CorrTr.corr_tr
