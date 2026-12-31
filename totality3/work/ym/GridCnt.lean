/-
  ym/GridCnt — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, part 17): the number of grid points near every small field.
  As in ym/GridBe: η > 0 with 192 η² ≤ 1, a h = η, the small fields are the x with coordinates at most 2 η, and the points of the grid are
  b h − 4 η, b < 8 a = q N.
    nxL, nxU   the steps which bring the centre of the reference sum to x, and μ x to the centre of the larger reference sum
    cnt_lo     (1 − δ) Rf ≤ Σ_b (1 − |b h − 4 η − x|²)^M
    cnt_up     p³ Σ_b (1 − |μ (b h − 4 η − x)|²)^M ≤ q³ (1 + 3 δ) Rf,  μ = p/q
    Gd, gd_ex  the good degrees; there are arbitrarily large ones
    cnt        **for a good degree M there is s > 0 such that both hold for every small field x and every such grid with p h ≤ s**
  With ym/BumpIn the first sum is below and the second above the sum of the bump of the group.  The points outside the small fields and the change
  of the function under the bump are not treated here.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.GridBe
import ym.ConcHalf

namespace GridCnt

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open SU2Char (cN)
open BlockSum GridCmp GridBump BumpIn GridCount BumpTail BumpPick GridBe
open RadMom (ab)
open YMChain (Pos)

theorem cu_ad (k : Nat) (x y : Q) : ratR.add (cu k x) (cu k y) = cu k (ratR.add x y) := by
  unfold cu
  lib_ring

theorem le_cu (q : Nat) (hq : 1 ≤ q) (y : Q) (y0 : ratO.le ratR.zero y) : ratO.le y (cu q y) := by
  have k : ∀ z, ratO.le ratR.zero z → ratO.le z (ratR.mul (cN ratR q) z) := fun z z0 => by
    have a := cn_le hq
    rw [n1] at a
    exact of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ a) z0) (by lib_ring)
  have y1 := ratO.mul_nonneg _ _ (cn_nn q) y0
  have y2 := ratO.mul_nonneg _ _ (cn_nn q) y1
  exact ratO.le_trans _ _ _ (k y y0) (ratO.le_trans _ _ _ (k _ y1) (k _ y2))

section
variable (η h : Q) (a : Nat) (h0 : ratO.le ratR.zero h) (g : Ah η h a) (e0 : Pos ratR ratO η) (hη : ratO.le h η)

/-- the centre in the coordinate of the grid -/
def Xc (x : Q) : Q := ratR.add (ratR.add (ratR.add η η) (ratR.add η η)) x

include h0 g e0 hη in
theorem nxL (x : Q) (hx : ab ratR ratO x (ratR.add η η)) : ∃ t r, t + a * 4 + r = a * 8 ∧ Nx h (D8 η) (ratR.add η η) (Xc η x) t (a * 4) h := by
  have n0 := e0.1
  have n2 := nn_add ratR ratO _ _ n0 n0
  have u1 := to_sub ratR ratO _ _ hx.1
  have u2 := to_sub ratR ratO _ _ hx.2
  have uh := to_sub ratR ratO _ _ hη
  obtain ⟨t, ht, hc⟩ := fl h h0 (ratR.add (ratR.add η η) x) (of_cert ratR ratO _ _ _ u2 (by lib_ring)) (a * 4) (by
    rw [c4 η h a g]
    exact of_cert ratR ratO _ _ _ u1 (by lib_ring))
  obtain ⟨r, hr⟩ := ConcHalf.le_ex t (a * 4) ht
  have er : t + a * 4 + r = a * 8 := Eq.trans (show t + a * 4 + r = (t + r) + a * 4 by lib_nat) (by
    rw [← hr]
    lib_nat)
  have c : ab ratR ratO (ratR.add (ratR.add (ratR.mul (cN ratR t) h) (ratR.add η η)) (ratR.neg (Xc η x))) h := by
    have e : ratR.add (ratR.add (ratR.mul (cN ratR t) h) (ratR.add η η)) (ratR.neg (Xc η x)) = ratR.add (ratR.mul (cN ratR t) h) (ratR.neg (ratR.add (ratR.add η η) x)) := by
      unfold Xc
      lib_ring
    rw [e]
    exact hc
  have s : ∀ i, i < a * 4 → ab ratR ratO (pt h (ratR.add η η) i) (ratR.add η η) := fun i hi => by
    have b := ih h h0 i _ (Nat.le_of_lt hi)
    rw [c4 η h a g] at b
    unfold pt
    exact ⟨of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ b.2) (by lib_ring), of_cert ratR ratO _ _ _ b.1 (by lib_ring)⟩
  have d1 : ratO.le (ratR.add η η) (D8 η) := by
    unfold D8
    exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ n2 (nn_add ratR ratO _ _ n2 n2)) (by lib_ring)
  have d2 : ratO.le (ratR.add h (ratR.add η η)) (D8 η) := by
    unfold D8
    exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ uh (nn_add ratR ratO _ _ n0 (nn_add ratR ratO _ _ n2 n2))) (by lib_ring)
  refine ⟨t, r, er, c, fun i hi => RadMom.ab_le ratR ratO _ _ _ (s i hi) d1, fun i hi => ?_⟩
  have e : pt h (Xc η x) (t + i) = ratR.add (ratR.add (ratR.add (ratR.mul (cN ratR t) h) (ratR.add η η)) (ratR.neg (Xc η x))) (pt h (ratR.add η η) i) := by
    unfold pt
    rw [SU2Char.cN_add]
    lib_ring
  rw [e]
  exact RadMom.ab_le ratR ratO _ _ _ (RadMom.ab_add ratR ratO _ _ _ _ c (s i hi)) d2

variable (p q N : Nat) (μ : Q) (m0 : ratO.le ratR.zero μ) (m1 : ratO.le μ ratR.one) (em : ratR.mul μ (cN ratR q) = cN ratR p) (hpq : p ≤ q) (eN : a * 8 = q * N)

include g em eN in
theorem cpN : ratR.mul (cN ratR (p * N)) h = ratR.mul μ (D8 η) := by
  have e := c8 η h a g
  rw [eN, SU2CharExp.cN_mul] at e
  rw [SU2CharExp.cN_mul, ← em]
  unfold D8
  rw [← e]
  lib_ring

include h0 g e0 m0 m1 em eN in
/-- the coordinates of the wider bump, on the smaller grid -/
theorem sxU (x : Q) (hx : ab ratR ratO x (ratR.add η η)) (i : Nat) (hi : i < p * N) : ab ratR ratO (pt h (ratR.mul μ (Xc η x)) i) (D6 η) := by
  have n0 := e0.1
  have n2 := nn_add ratR ratO _ _ n0 n0
  have u1 := to_sub ratR ratO _ _ hx.1
  have u2 := to_sub ratR ratO _ _ hx.2
  have b := ih h h0 i _ (Nat.le_of_lt hi)
  rw [cpN η h a g p q N μ em eN] at b
  have w := to_sub ratR ratO _ _ m1
  have b2 := to_sub ratR ratO _ _ b.2
  have b1 := b.1
  unfold pt
  generalize ratR.mul (cN ratR i) h = y at b1 b2 ⊢
  constructor
  · -- 6 η − μ (8 η − X) = (1 − μ)(8 η − X) + (X − 2 η)
    have k1 : ratO.le ratR.zero (ratR.add (D8 η) (ratR.neg (Xc η x))) := by
      refine ratO.le_trans _ _ _ (nn_add ratR ratO _ _ u1 n2) (R2aAbs.leq ratR ratO _ _ ?_)
      unfold D8 Xc
      lib_ring
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ b2 (ratO.mul_nonneg _ _ w k1)) u2) ?_
    unfold D8 D6 Xc
    lib_ring
  · -- 6 η − μ X = (1 − μ) X + (6 η − X)
    have k1 : ratO.le ratR.zero (Xc η x) := by
      refine ratO.le_trans _ _ _ (nn_add ratR ratO _ _ u2 n2) (R2aAbs.leq ratR ratO _ _ ?_)
      unfold Xc
      lib_ring
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ b1 (ratO.mul_nonneg _ _ w k1)) u1) ?_
    unfold D6 Xc
    lib_ring

include h0 g e0 hη m0 m1 em hpq eN in
theorem nxU (x : Q) (hx : ab ratR ratO x (ratR.add η η)) :
    ∃ t r, t + p * N + r = a * 4 + a * 4 + a * 6 ∧ Nx h (D8 η) (ratR.mul μ (Xc η x)) (D6 η) t (p * N) h := by
  have n0 := e0.1
  have n2 := nn_add ratR ratO _ _ n0 n0
  have u1 := to_sub ratR ratO _ _ hx.1
  have u2 := to_sub ratR ratO _ _ hx.2
  have uh := to_sub ratR ratO _ _ hη
  have w := to_sub ratR ratO _ _ m1
  have k1 : ratO.le ratR.zero (Xc η x) := by
    refine ratO.le_trans _ _ _ (nn_add ratR ratO _ _ u2 n2) (R2aAbs.leq ratR ratO _ _ ?_)
    unfold Xc
    lib_ring
  obtain ⟨t, ht, hc⟩ := fl h h0 (ratR.add (D6 η) (ratR.neg (ratR.mul μ (Xc η x)))) (by
      refine ratO.le_trans _ _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ w k1) u1) (R2aAbs.leq ratR ratO _ _ ?_)
      unfold D6 Xc
      lib_ring) (a * 6) (by
      rw [c6 η h a g]
      refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ m0 k1) ?_
      unfold D6
      lib_ring)
  obtain ⟨r2, hr2⟩ := ConcHalf.le_ex t (a * 6) ht
  obtain ⟨r1, hr1⟩ := ConcHalf.le_ex (p * N) (q * N) (Nat.mul_le_mul_right N hpq)
  have er : t + p * N + (r1 + r2) = a * 4 + a * 4 + a * 6 := Eq.trans (show t + p * N + (r1 + r2) = (p * N + r1) + (t + r2) by lib_nat) (by
    rw [← hr1, ← hr2, ← eN]
    lib_nat)
  have c : ab ratR ratO (ratR.add (ratR.add (ratR.mul (cN ratR t) h) (ratR.mul μ (Xc η x))) (ratR.neg (D6 η))) h := by
    have e : ratR.add (ratR.add (ratR.mul (cN ratR t) h) (ratR.mul μ (Xc η x))) (ratR.neg (D6 η)) =
        ratR.add (ratR.mul (cN ratR t) h) (ratR.neg (ratR.add (D6 η) (ratR.neg (ratR.mul μ (Xc η x))))) := by lib_ring
    rw [e]
    exact hc
  have s := sxU η h a h0 g e0 p q N μ m0 m1 em eN x hx
  have d1 : ratO.le (D6 η) (D8 η) := by
    unfold D6 D8
    exact of_cert ratR ratO _ _ _ n2 (by lib_ring)
  have d2 : ratO.le (ratR.add h (D6 η)) (D8 η) := by
    unfold D6 D8
    exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ uh n0) (by lib_ring)
  refine ⟨t, r1 + r2, er, c, fun i hi => RadMom.ab_le ratR ratO _ _ _ (s i hi) d1, fun i hi => ?_⟩
  have e : pt h (D6 η) (t + i) = ratR.add (ratR.add (ratR.add (ratR.mul (cN ratR t) h) (ratR.mul μ (Xc η x))) (ratR.neg (D6 η))) (pt h (ratR.mul μ (Xc η x)) i) := by
    unfold pt
    rw [SU2Char.cN_add]
    lib_ring
  rw [e]
  exact RadMom.ab_le ratR ratO _ _ _ (RadMom.ab_add ratR ratO _ _ _ _ c (s i hi)) d2

include h0 g e0 m0 m1 em eN in
theorem blU (x : Q) (hx : ab ratR ratO x (ratR.add η η)) :
    Bl (fun i => ratR.mul μ (pt h (Xc η x) i)) (pt h (ratR.mul μ (Xc η x))) (ratR.add (ratR.mul (cN ratR p) h) ratR.zero) (D8 η) p q N := by
  have n0 := e0.1
  have n2 := nn_add ratR ratO _ _ n0 n0
  have u1 := to_sub ratR ratO _ _ hx.1
  have u2 := to_sub ratR ratO _ _ hx.2
  have d1 : ratO.le (D6 η) (D8 η) := by
    unfold D6 D8
    exact of_cert ratR ratO _ _ _ n2 (by lib_ring)
  refine wd h (D8 η) h0 μ m0 p q N em (Xc η x) (fun j hj i hi => ?_) (fun j hj k hk => RadMom.ab_le ratR ratO _ _ _ (sxU η h a h0 g e0 p q N μ m0 m1 em eN x hx _ (ix hj hk)) d1)
  have l := ix hj hi
  rw [← eN] at l
  have b := ih h h0 _ _ (Nat.le_of_lt l)
  rw [c8 η h a g] at b
  have v : ab ratR ratO (pt h (Xc η x) (q * j + i)) (D8 η) := by
    unfold pt
    constructor
    · refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ b.2) (nn_add ratR ratO _ _ u2 n2)) ?_
      unfold D8 Xc
      lib_ring
    · refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ b.1 (nn_add ratR ratO _ _ u1 n2)) ?_
      unfold D8 Xc
      lib_ring
  have d0 := RadMom.ab_nn ratR ratO _ _ v
  exact RadMom.ab_le ratR ratO _ _ _ (RadMom.ab_mul ratR ratO _ _ _ m0 v) (of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ m1) d0) (by lib_ring))

variable (h3 : ratO.le (ratR.add (ratR.add (ratR.mul (D8 η) (D8 η)) (ratR.mul (D8 η) (D8 η))) (ratR.mul (D8 η) (D8 η))) ratR.one)
variable (M : Nat) (δ : Q) (d0 : ratO.le ratR.zero δ)

/-- 8 a³ (1 − 3 η²)^M -/
def bt : Q := cu (a * 2) (PolyCut.pw ratR (Bq η) (M + M))

include h0 g e0 hη h3 d0 in
/-- **from below** -/
theorem cnt_lo (s1 : ratO.le (cu (a * 4) (ratR.mul (cN ratR (M + M)) (er (D8 η) h))) (ratR.mul δ (bt η a M)))
    (x1 x2 x3 : Q) (k1 : ab ratR ratO x1 (ratR.add η η)) (k2 : ab ratR ratO x2 (ratR.add η η)) (k3 : ab ratR ratO x3 (ratR.add η η)) :
    ratO.le (ratR.mul (ratR.add ratR.one (ratR.neg δ)) (Rf η h a (M + M))) (sg (M + M) h (Xc η x1) (Xc η x2) (Xc η x3) (a * 8)) := by
  obtain ⟨t1, r1, e1, w1⟩ := nxL η h a h0 g e0 hη x1 k1
  obtain ⟨t2, r2, e2, w2⟩ := nxL η h a h0 g e0 hη x2 k2
  obtain ⟨t3, r3, e3, w3⟩ := nxL η h a h0 g e0 hη x3 k3
  have m : ratO.le (Rf η h a (M + M)) _ := mv (M + M) h (D8 η) h3 _ _ _ _ _ _ h h0 t1 t2 t3 (a * 4) r1 r2 r3 (a * 8) e1 e2 e3 w1 w2 w3 (fun _ _ _ => pw_even _ M)
  have lo : ratO.le (bt η a M) (Rf η h a (M + M)) := rf_lo η h a h0 g e0 h3 M
  have l := ratO.mul_nonneg _ _ d0 (to_sub ratR ratO _ _ lo)
  exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ m) (to_sub ratR ratO _ _ s1)) l) (by lib_ring)

include h0 g e0 hη m0 m1 em hpq eN h3 d0 in
/-- **from above** -/
theorem cnt_up (hq : 1 ≤ q)
    (hs : ratO.le (ratR.add (cu (a * 4 + a * 4 + a * 6) (PolyCut.pw ratR (Aq η) (M + M))) (ratR.add (cu (a * 4 + a * 4 + a * 6) (PolyCut.pw ratR (Aq η) (M + M)))
      (cu (a * 4 + a * 4 + a * 6) (PolyCut.pw ratR (Aq η) (M + M))))) (ratR.mul δ (bt η a M)))
    (s1 : ratO.le (cu (p * N) (ratR.mul (cN ratR (M + M)) (er (D8 η) h))) (ratR.mul δ (bt η a M)))
    (s2 : ratO.le (cu (p * (q * N)) (ratR.mul (cN ratR (M + M)) (er (D8 η) (ratR.add (ratR.mul (cN ratR p) h) ratR.zero)))) (ratR.mul δ (bt η a M)))
    (x1 x2 x3 : Q) (k1 : ab ratR ratO x1 (ratR.add η η)) (k2 : ab ratR ratO x2 (ratR.add η η)) (k3 : ab ratR ratO x3 (ratR.add η η)) :
    ratO.le (cu p (GridCmp.s3 ratR (fun i j k => bp (M + M) (ratR.mul μ (pt h (Xc η x1) i)) (ratR.mul μ (pt h (Xc η x2) j)) (ratR.mul μ (pt h (Xc η x3) k))) (a * 8)))
      (cu q (ratR.mul (ratR.add ratR.one (ratR.add δ (ratR.add δ δ))) (Rf η h a (M + M)))) := by
  obtain ⟨t1, r1, e1, w1⟩ := nxU η h a h0 g e0 hη p q N μ m0 m1 em hpq eN x1 k1
  obtain ⟨t2, r2, e2, w2⟩ := nxU η h a h0 g e0 hη p q N μ m0 m1 em hpq eN x2 k2
  obtain ⟨t3, r3, e3, w3⟩ := nxU η h a h0 g e0 hη p q N μ m0 m1 em hpq eN x3 k3
  have m := up (M + M) h (D8 η) h3 h0 μ m0 p q N em (Xc η x1) (Xc η x2) (Xc η x3) (D6 η) (D6 η) (D6 η) h h0 t1 t2 t3 r1 r2 r3 _ e1 e2 e3
    (blU η h a h0 g e0 p q N μ m0 m1 em eN x1 k1) (blU η h a h0 g e0 p q N μ m0 m1 em eN x2 k2) (blU η h a h0 g e0 p q N μ m0 m1 em eN x3 k3) w1 w2 w3 (fun _ _ _ => pw_even _ M)
  have lo : ratO.le (bt η a M) (Rf η h a (M + M)) := rf_lo η h a h0 g e0 h3 M
  have b0 : ratO.le ratR.zero (bt η a M) := by
    have z := (pw_m (Bq η) (Bq η) (B0 η e0 h3).1 (ratO.le_refl _) (M + M)).2
    have c := cn_nn (a * 2)
    exact ratO.mul_nonneg _ _ c (ratO.mul_nonneg _ _ c (ratO.mul_nonneg _ _ c z))
  have tl := rf_up η h a h0 g e0 h3 M δ d0 hs
  have l := MeasLoss.ml _ _ _ d0 lo
  have v : ∀ E, ratR.mul (vo p q N) (ratR.mul (vo p q N) (ratR.mul (vo p q N) E)) = cu (p * (q * N)) E := fun E => by
    unfold vo cu
    rw [SU2CharExp.cN_mul, SU2CharExp.cN_mul]
  rw [v, ← eN] at m
  rw [← eN] at s2
  refine ratO.le_trans _ _ _ m ?_
  have f1 := cu_mo q _ _ (ratO.add_le_add _ _ _ _ tl (ratO.le_trans _ _ _ s1 l))
  have f2 := ratO.le_trans _ _ _ (ratO.le_trans _ _ _ s2 l) (le_cu q hq _ (ratO.mul_nonneg _ _ d0 (ratO.le_trans _ _ _ b0 lo)))
  refine ratO.le_trans _ _ _ (ratO.add_le_add _ _ _ _ f1 f2) (R2aAbs.leq ratR ratO _ _ ?_)
  rw [cu_ad]
  refine congrArg (cu q) ?_
  lib_ring
end

/-- a good degree: the tail of the reference sum is at most the part δ of the middle -/
def Gd (η δ : Q) (M : Nat) : Prop := ∀ N k, N ≤ 7 * k →
  ratO.le (ratR.add (cu N (PolyCut.pw ratR (Aq η) (M + M))) (ratR.add (cu N (PolyCut.pw ratR (Aq η) (M + M))) (cu N (PolyCut.pw ratR (Aq η) (M + M)))))
    (ratR.mul δ (cu k (PolyCut.pw ratR (Bq η) (M + M))))

theorem gd_ex (K0 : Nat) (η δ : Q) (e0 : Pos ratR ratO η) (d0 : Pos ratR ratO δ)
    (h3 : ratO.le (ratR.add (ratR.add (ratR.mul (D8 η) (D8 η)) (ratR.mul (D8 η) (D8 η))) (ratR.mul (D8 η) (D8 η))) ratR.one) : ∃ M, K0 ≤ M ∧ Gd η δ M :=
  pk_ev K0 (Aq η) (Bq η) δ 7 (A0 η h3) (B0 η e0 h3) (AB η e0) d0

/-- **the choice of the step** -/
theorem cnt (M : Nat) (η δ μ : Q) (p q : Nat) (e0 : Pos ratR ratO η) (d0 : Pos ratR ratO δ) (m0 : ratO.le ratR.zero μ) (m1 : ratO.le μ ratR.one)
    (em : ratR.mul μ (cN ratR q) = cN ratR p) (hp : 1 ≤ p) (hpq : p ≤ q)
    (h3 : ratO.le (ratR.add (ratR.add (ratR.mul (D8 η) (D8 η)) (ratR.mul (D8 η) (D8 η))) (ratR.mul (D8 η) (D8 η))) ratR.one) (hM : Gd η δ M) :
    ∃ s, Pos ratR ratO s ∧ ∀ (h : Q) (a N : Nat), ratO.le ratR.zero h → Ah η h a → ratO.le h η → a * 8 = q * N → ratO.le (ratR.mul (cN ratR p) h) s →
      ∀ x1 x2 x3, ab ratR ratO x1 (ratR.add η η) → ab ratR ratO x2 (ratR.add η η) → ab ratR ratO x3 (ratR.add η η) →
        ratO.le (ratR.mul (ratR.add ratR.one (ratR.neg δ)) (Rf η h a (M + M))) (sg (M + M) h (Xc η x1) (Xc η x2) (Xc η x3) (a * 8)) ∧
        ratO.le (cu p (GridCmp.s3 ratR (fun i j k => bp (M + M) (ratR.mul μ (pt h (Xc η x1) i)) (ratR.mul μ (pt h (Xc η x2) j)) (ratR.mul μ (pt h (Xc η x3) k))) (a * 8)))
          (cu q (ratR.mul (ratR.add ratR.one (ratR.add δ (ratR.add δ δ))) (Rf η h a (M + M)))) := by
  have n2 := nn_add ratR ratO _ _ e0.1 e0.1
  have n4 := nn_add ratR ratO _ _ n2 n2
  obtain ⟨s, s0, hs⟩ := pk_st (Bq η) (D8 η) δ (4 * p + 4) (M + M) (B0 η e0 h3) (nn_add ratR ratO _ _ n4 n4) d0
  refine ⟨s, s0, fun h a N h0 g hη eN hh x1 x2 x3 k1 k2 k3 => ?_⟩
  have h1 : ratO.le h (ratR.mul (cN ratR p) h) := by
    have t := cn_le hp
    rw [n1] at t
    exact of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ t) h0) (by lib_ring)
  have hs' := ratO.le_trans _ _ _ h1 hh
  have c4' : 4 * (a * 2) ≤ (4 * p + 4) * (a * 2) := Nat.mul_le_mul_right _ (Nat.le_add_left 4 (4 * p))
  have l1 : a * 4 ≤ (4 * p + 4) * (a * 2) := Nat.le_trans (show a * 4 ≤ 4 * (a * 2) by lib_nat_le) c4'
  have l2 : p * N ≤ (4 * p + 4) * (a * 2) := Nat.le_trans (Nat.mul_le_mul_right N hpq) (Nat.le_trans (Nat.le_of_eq (eN.symm.trans (show a * 8 = 4 * (a * 2) by lib_nat))) c4')
  have l3 : p * (q * N) ≤ (4 * p + 4) * (a * 2) := by
    rw [← eN]
    exact Nat.le_trans (Nat.le_of_eq (show p * (a * 8) = 4 * p * (a * 2) by lib_nat)) (Nat.mul_le_mul_right _ (Nat.le_add_right (4 * p) 4))
  have z : ratR.add (ratR.mul (cN ratR p) h) ratR.zero = ratR.mul (cN ratR p) h := by lib_ring
  refine ⟨cnt_lo η h a h0 g e0 hη h3 M δ d0.1 (hs h h0 hs' _ _ l1) x1 x2 x3 k1 k2 k3,
    cnt_up η h a h0 g e0 hη p q N μ m0 m1 em hpq eN h3 M δ d0.1 (Nat.le_trans hp hpq) (hM _ _ (Nat.le_of_eq (show a * 4 + a * 4 + a * 6 = 7 * (a * 2) by lib_nat)))
      (hs h h0 hs' _ _ l2) (hs _ (by
        rw [z]
        exact ratO.mul_nonneg _ _ (cn_nn p) h0) (by
        rw [z]
        exact hh) _ _ l3) x1 x2 x3 k1 k2 k3⟩

end GridCnt
#print axioms GridCnt.cu_ad
#print axioms GridCnt.le_cu
#print axioms GridCnt.nxL
#print axioms GridCnt.cpN
#print axioms GridCnt.sxU
#print axioms GridCnt.nxU
#print axioms GridCnt.blU
#print axioms GridCnt.cnt_lo
#print axioms GridCnt.cnt_up
#print axioms GridCnt.cnt
#print axioms GridCnt.gd_ex
