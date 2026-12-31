/-
  ym/LinkGap — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route e, part 3): the curl controls the small coordinates
  of the links along a line, for every holonomy.
    fo_y     **the form of a plaquette in the coordinates y of the chart: (y₁ − 1) + (x₁·y₂ − 1) + (x₁x₂x₃*·y₃* − 1) + (P·y₄* − 1) + (P − 1)**, where
             a·y = a y a* and P is the plaquette of the base links x
    end_b    |A(z)|² ≤ 2 m Σ_{i<m} |D A(z_i)|² + 2 |A(z_m)|² along a walk z_0, …, z_m
    src      |D A|² ≤ 2 |G|² + 2 |e|² when D A = G − e
    lev      **if |D A|² ≤ T at the sites of the walk and |A(z_m)|² ≤ b, then |A(z)|² ≤ 2 m² T + 2 b**
  In the tree gauge the links in the direction of the walk have y = 1, so there D A is the curl up to the rotation by P, and the walk ends at a link of
  the tree; no gap from the holonomies is used.  The three steps of the tree and the error from P ≠ 1 are not put together here.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.CovGap
import ym.PlaqBack

namespace LinkGap

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open YMChain UVRec
open TwistGap (H4 V3 qn qm qc nr cr ad ng)
open SheetSum (qo qa qg h4_ext)
open RectStokes
open ExpProdE (sumR)
open SU2Char (cN)
open CurlMove (m1 cu hh plq)
open PlaqBack (fo rd)
open AdGap (rot df3)
open CovGap (it tr dd)

/-! ## the form in the coordinates of the chart -/

theorem cjm (a b h : H4 Q) : cj ratR (qm ratR a b) h = cj ratR a (cj ratR b h) := by
  unfold RectStokes.cj
  rw [qc_qm]
  repeat rw [qm_assoc]

theorem cjc (a h : H4 Q) (ua : qn ratR a = ratR.one) : cj ratR a (cj ratR (qc ratR a) h) = h := by
  rw [← cjm, inv_r ratR a ua]
  apply h4_ext <;>
  · cases h with | mk w v =>
    cases v
    dsimp only [RectStokes.cj, SheetSum.qo, TwistGap.qm, TwistGap.qc, TwistGap.dot, TwistGap.cr, TwistGap.ad, TwistGap.ng, TwistGap.sc]
    lib_ring

theorem qa0 (h : H4 Q) : qa ratR ⟨ratR.zero, ⟨ratR.zero, ratR.zero, ratR.zero⟩⟩ h = h := by
  apply h4_ext <;>
  · cases h with | mk w v =>
    cases v
    dsimp only [SheetSum.qa, TwistGap.ad]
    lib_ring

/-- **the form of a plaquette in the chart** -/
theorem fo_y (x y : Nat → H4 Q) (ux : ∀ l, qn ratR (x l) = ratR.one) (p : Nat × Nat × Nat × Nat) : fo ratR x (rd ratR x y) p =
    qa ratR (qa ratR (qa ratR (qa ratR (m1 ratR (y p.1)) (m1 ratR (cj ratR (x p.1) (y p.2.1))))
      (m1 ratR (cj ratR (qm ratR (qm ratR (x p.1) (x p.2.1)) (qc ratR (x p.2.2.1))) (qc ratR (y p.2.2.1)))))
      (m1 ratR (cj ratR (plq ratR x p) (qc ratR (y p.2.2.2))))) (m1 ratR (plq ratR x p)) := by
  have e1 : cj ratR (x p.1) (rd ratR x y p.1) = y p.1 := cjc _ _ (ux _)
  have e2 : cj ratR (qm ratR (x p.1) (x p.2.1)) (rd ratR x y p.2.1) = cj ratR (x p.1) (y p.2.1) := by
    rw [cjm]
    exact congrArg (cj ratR (x p.1)) (cjc _ _ (ux _))
  have e3 : cj ratR (qm ratR (x p.1) (x p.2.1)) (qc ratR (rd ratR x y p.2.2.1)) = cj ratR (qm ratR (qm ratR (x p.1) (x p.2.1)) (qc ratR (x p.2.2.1))) (qc ratR (y p.2.2.1)) := by
    unfold PlaqBack.rd
    rw [CurlMove.cj_qc, ← cjm]
  have e4 : cj ratR (qm ratR (qm ratR (x p.1) (x p.2.1)) (qc ratR (x p.2.2.1))) (qc ratR (rd ratR x y p.2.2.2)) = cj ratR (plq ratR x p) (qc ratR (y p.2.2.2)) := by
    unfold PlaqBack.rd
    rw [CurlMove.cj_qc, ← cjm]
    rfl
  show qa ratR (qa ratR (qa ratR (qa ratR (qa ratR ⟨ratR.zero, ⟨ratR.zero, ratR.zero, ratR.zero⟩⟩ (m1 ratR (cj ratR (x p.1) (rd ratR x y p.1))))
    (m1 ratR (cj ratR (qm ratR (x p.1) (x p.2.1)) (rd ratR x y p.2.1)))) (m1 ratR (cj ratR (qm ratR (x p.1) (x p.2.1)) (qc ratR (rd ratR x y p.2.2.1)))))
    (m1 ratR (cj ratR (qm ratR (qm ratR (x p.1) (x p.2.1)) (qc ratR (x p.2.2.1))) (qc ratR (rd ratR x y p.2.2.2))))) (m1 ratR (plq ratR x p)) = _
  rw [e1, e2, e3, e4, qa0]

/-! ## along a line -/

/-- |a|² ≤ 2 |b − a|² + 2 |b|² -/
theorem tri (a b : V3 Q) : ratO.le (nr ratR a) (ratR.add (ratR.add (nr ratR (df3 ratR b a)) (nr ratR (df3 ratR b a))) (ratR.add (nr ratR b) (nr ratR b))) := by
  refine of_cert ratR ratO _ _ _ (TwistGap.nr0 ratR ratO (ad ratR b (df3 ratR b a))) ?_
  cases a
  cases b
  dsimp only [AdGap.df3, TwistGap.nr, TwistGap.dot, TwistGap.ad, TwistGap.ng]
  lib_ring

/-- **a source** -/
theorem src (d g e : V3 Q) (h : d = df3 ratR g e) : ratO.le (nr ratR d) (ratR.add (ratR.add (nr ratR g) (nr ratR g)) (ratR.add (nr ratR e) (nr ratR e))) := by
  rw [h]
  refine of_cert ratR ratO _ _ _ (TwistGap.nr0 ratR ratO (ad ratR g e)) ?_
  cases g
  cases e
  dsimp only [AdGap.df3, TwistGap.nr, TwistGap.dot, TwistGap.ad, TwistGap.ng]
  lib_ring

section
variable {A : Type} (σ : A → A) (U : A → H4 Q) (uU : ∀ z, qn ratR (U z) = ratR.one) (F : A → V3 Q) (z : A) (m : Nat)

include uU in
/-- **a field along a walk** -/
theorem end_b : ratO.le (nr ratR (F z)) (ratR.add (ratR.add (ratR.mul (cN ratR m) (sumR ratR (fun i => dd σ U F (it σ i z)) m))
      (ratR.mul (cN ratR m) (sumR ratR (fun i => dd σ U F (it σ i z)) m))) (ratR.add (nr ratR (F (it σ m z))) (nr ratR (F (it σ m z))))) := by
  have t := AdGap.tel (fun i => rot ratR (tr σ U z i) (F (it σ i z))) m
  rw [CovGap.sum_cg _ _ (CovGap.walk σ U uU F z) m] at t
  have t' : ratO.le (nr ratR (df3 ratR (rot ratR (tr σ U z m) (F (it σ m z))) (F z))) (ratR.mul (cN ratR m) (sumR ratR (fun i => dd σ U F (it σ i z)) m)) := by
    have e : rot ratR (tr σ U z 0) (F (it σ 0 z)) = F z := CovGap.rot_one (F z)
    have t2 : ratO.le (nr ratR (df3 ratR (rot ratR (tr σ U z m) (F (it σ m z))) (rot ratR (tr σ U z 0) (F (it σ 0 z))))) _ := t
    rw [e] at t2
    exact t2
  have r := tri (F z) (rot ratR (tr σ U z m) (F (it σ m z)))
  rw [CovGap.rot_nr _ _ (CovGap.tr_un σ U uU z m)] at r
  have s := to_sub ratR ratO _ _ t'
  refine ratO.le_trans _ _ _ r (of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ s s) ?_)
  generalize nr ratR (F (it σ m z)) = x1
  generalize nr ratR (df3 ratR (rot ratR (tr σ U z m) (F (it σ m z))) (F z)) = x2
  generalize ratR.mul (cN ratR m) (sumR ratR (fun i => dd σ U F (it σ i z)) m) = x3
  lib_ring

/-- a sum of small terms -/
theorem sum_up (f : Nat → Q) (T : Q) : ∀ m, (∀ i, i < m → ratO.le (f i) T) → ratO.le (sumR ratR f m) (ratR.mul (cN ratR m) T)
  | 0, _ => R2aAbs.leq ratR ratO _ _ (by
    show ratR.zero = ratR.mul ratR.zero T
    lib_ring)
  | m + 1, h => of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ (sum_up f T m (fun i hi => h i (Nat.lt_succ_of_lt hi)))) (to_sub ratR ratO _ _ (h m (Nat.lt_succ_self m)))) (by
    show ratR.add (ratR.mul (ratR.add ratR.one (cN ratR m)) T) (ratR.neg (ratR.add (sumR ratR f m) (f m))) = _
    generalize sumR ratR f m = x
    generalize f m = y
    generalize cN ratR m = c
    lib_ring)

include uU in
/-- **one step of the tree** -/
theorem lev (T b : Q) (h : ∀ i, i < m → ratO.le (dd σ U F (it σ i z)) T) (hb : ratO.le (nr ratR (F (it σ m z))) b) :
    ratO.le (nr ratR (F z)) (ratR.add (ratR.add (ratR.mul (ratR.mul (cN ratR m) (cN ratR m)) T) (ratR.mul (ratR.mul (cN ratR m) (cN ratR m)) T)) (ratR.add b b)) := by
  have s := ratO.mul_nonneg _ _ (B2Box.cN_nn ratR ratO IntBox.one_nn' m) (to_sub ratR ratO _ _ (sum_up (fun i => dd σ U F (it σ i z)) T m h))
  have s' := to_sub ratR ratO _ _ hb
  refine ratO.le_trans _ _ _ (end_b σ U uU F z m) (of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ s s) (nn_add ratR ratO _ _ s' s')) ?_)
  generalize nr ratR (F (it σ m z)) = x1
  generalize sumR ratR (fun i => dd σ U F (it σ i z)) m = x2
  generalize cN ratR m = c
  lib_ring
end

end LinkGap
#print axioms LinkGap.cjm
#print axioms LinkGap.cjc
#print axioms LinkGap.qa0
#print axioms LinkGap.fo_y
#print axioms LinkGap.tri
#print axioms LinkGap.src
#print axioms LinkGap.end_b
#print axioms LinkGap.sum_up
#print axioms LinkGap.lev
