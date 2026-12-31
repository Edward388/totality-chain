/-
  ym/GridFar — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, part 23): the count of the grid points near any point of
  the group, small or not, is at most a constant times the reference sum.
    mx, mx3    a largest value over a finite set of indices
    tri_g      1 − S(g,g') ≤ 4 (1 − S(g,x)) when g' is at least as near to x as g
    ha_far     so the bump at x is below the bump of half the width factor at g'
    cnt_w      ym/GridCnt.cnt_up for centres at distance 4 η, when 2 μ ≤ 1
    far        **for a good degree M there is s > 0: p³ J(x) ≤ (2 q)³ (1 + 3 δ) Rf for every unit quaternion x and every grid with p h ≤ s**
  The constant does not depend on M.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.GridIn
import ym.LinkOsc

namespace GridFar

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open SU2Char (cN)
open BlockSum GridCmp GridBump CayLink BumpIn GridCount BumpTail BumpPick GridBe GridCnt GridPt GridCon
open TwistGap (V3 H4 nr qn)
open RadMom (ab)
open YMChain (Pos)
open StepCost (S)

/-! ## a largest value -/

theorem mx {T : Type} (v : T → Q) (P : Nat → T → Prop) : ∀ n, 0 < n → (∀ i, i < n → ∃ t, P i t ∧ ∀ t', P i t' → ratO.le (v t') (v t)) →
    ∃ t, (∃ i, i < n ∧ P i t) ∧ ∀ i, i < n → ∀ t', P i t' → ratO.le (v t') (v t)
  | 0, h, _ => absurd h (Nat.lt_irrefl 0)
  | 1, _, H => by
    obtain ⟨t, a, b⟩ := H 0 (Nat.zero_lt_succ 0)
    refine ⟨t, ⟨0, Nat.zero_lt_succ 0, a⟩, fun i hi t' ht => ?_⟩
    have e : i = 0 := Nat.le_antisymm (Nat.le_of_lt_succ hi) (Nat.zero_le i)
    rw [e] at ht
    exact b t' ht
  | n + 1 + 1, _, H => by
    obtain ⟨t, ⟨i, hi, a⟩, b⟩ := mx v P (n + 1) (Nat.zero_lt_succ n) (fun i hi => H i (Nat.lt_succ_of_lt hi))
    obtain ⟨u, c, d⟩ := H (n + 1) (Nat.lt_succ_self _)
    have sp : ∀ j, j < n + 1 + 1 → j < n + 1 ∨ j = n + 1 := fun j hj => Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj)
    cases ratO.le_total (v t) (v u) with
    | inl k =>
      refine ⟨u, ⟨n + 1, Nat.lt_succ_self _, c⟩, fun j hj t' ht => ?_⟩
      cases sp j hj with
      | inl z => exact ratO.le_trans _ _ _ (b j z t' ht) k
      | inr z =>
        rw [z] at ht
        exact d t' ht
    | inr k =>
      refine ⟨t, ⟨i, Nat.lt_succ_of_lt hi, a⟩, fun j hj t' ht => ?_⟩
      cases sp j hj with
      | inl z => exact b j z t' ht
      | inr z =>
        rw [z] at ht
        exact ratO.le_trans _ _ _ (d t' ht) k

theorem mx3 (n : Nat) (hn : 0 < n) (F : Nat → Nat → Nat → Q) : ∃ a b c, a < n ∧ b < n ∧ c < n ∧ ∀ i j k, i < n → j < n → k < n → ratO.le (F i j k) (F a b c) := by
  have h1 : ∀ i j, i < n → j < n → ∃ t : Nat × Nat × Nat, (∃ k, k < n ∧ t = (i, j, k)) ∧ ∀ k, k < n → ∀ t', t' = (i, j, k) → ratO.le (F t'.1 t'.2.1 t'.2.2) (F t.1 t.2.1 t.2.2) := fun i j _ _ =>
    mx (fun t : Nat × Nat × Nat => F t.1 t.2.1 t.2.2) (fun k t => t = (i, j, k)) n hn (fun k _ => ⟨(i, j, k), rfl, fun t' ht => by
      rw [ht]
      exact ratO.le_refl _⟩)
  have h2 : ∀ i, i < n → ∃ t : Nat × Nat × Nat, (∃ j, j < n ∧ ∃ k, k < n ∧ t = (i, j, k)) ∧ ∀ j, j < n → ∀ t', (∃ k, k < n ∧ t' = (i, j, k)) → ratO.le (F t'.1 t'.2.1 t'.2.2) (F t.1 t.2.1 t.2.2) := fun i hi =>
    mx (fun t : Nat × Nat × Nat => F t.1 t.2.1 t.2.2) (fun j t => ∃ k, k < n ∧ t = (i, j, k)) n hn (fun j hj => by
      obtain ⟨t, p, q⟩ := h1 i j hi hj
      exact ⟨t, p, fun t' ⟨k, hk, e⟩ => q k hk t' e⟩)
  obtain ⟨t, ⟨i, hi, j, hj, k, hk, e⟩, q⟩ := mx (fun t : Nat × Nat × Nat => F t.1 t.2.1 t.2.2) (fun i t => ∃ j, j < n ∧ ∃ k, k < n ∧ t = (i, j, k)) n hn (fun i hi => by
    obtain ⟨t, p, q⟩ := h2 i hi
    exact ⟨t, p, fun t' ⟨j, hj, r⟩ => q j hj t' r⟩)
  refine ⟨i, j, k, hi, hj, hk, fun i' j' k' hi' hj' hk' => ?_⟩
  have z := q i' hi' (i', j', k') ⟨j', hj', k', hk', rfl⟩
  rw [e] at z
  exact z

/-! ## the nearest grid point -/

theorem tri_g (l : Q) (hl : ratR.add l l = ratR.one) (l0 : ratO.le ratR.zero l) (g g' x : H4 Q) (u : qn ratR g = ratR.one) (u' : qn ratR g' = ratR.one) (ux : qn ratR x = ratR.one)
    (h : ratO.le (S ratR g x) (S ratR g' x)) :
    ratO.le (ratR.add ratR.one (ratR.neg (S ratR g g'))) (ratR.mul (ratR.add (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) (ratR.add ratR.one (ratR.neg (S ratR g x)))) := by
  have a := to_sub ratR ratO _ _ (LinkOsc.geo l hl l0 ratR.one ratR.one LimLe.one_pos.1 (ratR.one_mul _) x g g' ux u u')
  rw [GridIv.S_sy x g', GridIv.S_sy x g] at a
  have b := to_sub ratR ratO _ _ h
  exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ a (nn_add ratR ratO _ _ b b)) (by lib_ring)

theorem ga_l (l : Q) (hl : ratR.add l l = ratR.one) (a b c : Q) : ga (ratR.mul l a) (ratR.mul l b) (ratR.mul l c) =
    ratR.add ratR.one (ratR.neg (ratR.mul (ratR.mul l l) (ratR.add ratR.one (ratR.neg (ga a b c))))) := by
  unfold ga
  lib_ring

/-- **the bump at x is below a wider bump at the nearest grid point** -/
theorem ha_far (l : Q) (hl : ratR.add l l = ratR.one) (l0 : ratO.le ratR.zero l) (g g' x : H4 Q) (u : qn ratR g = ratR.one) (u' : qn ratR g' = ratR.one) (ux : qn ratR x = ratR.one)
    (h : ratO.le (S ratR g x) (S ratR g' x)) (a b c : Q) (k : ratO.le (ha l g g') (ga a b c)) :
    ratO.le (ha l g x) (ga (ratR.mul l a) (ratR.mul l b) (ratR.mul l c)) := by
  have t := to_sub ratR ratO _ _ (tri_g l hl l0 g g' x u u' ux h)
  have t2 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ l0 l0) l0) t
  have k2 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ l0 l0) (to_sub ratR ratO _ _ k)
  rw [ga_l l hl]
  unfold ha at k2 ⊢
  generalize ga a b c = z at k2 ⊢
  generalize S ratR g g' = s at t2 k2
  generalize S ratR g x = w at t2 ⊢
  have p := nn_add ratR ratO _ _ t2 k2
  have e1 : ratR.add (ratR.mul (ratR.mul (ratR.mul l l) l) (ratR.add (ratR.mul (ratR.add (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) (ratR.add ratR.one (ratR.neg w))) (ratR.neg (ratR.add ratR.one (ratR.neg s)))))
      (ratR.mul (ratR.mul l l) (ratR.add z (ratR.neg (ratR.mul l (ratR.add ratR.one s))))) =
      ratR.add (ratR.add (ratR.mul (ratR.mul (ratR.add l l) (ratR.add l l)) (ratR.mul l (ratR.add ratR.one (ratR.neg w)))) (ratR.mul (ratR.mul l l) z)) (ratR.neg (ratR.mul (ratR.mul l l) (ratR.add l l))) := by lib_ring
  rw [e1, hl] at p
  have e2 : ratR.add (ratR.add (ratR.mul (ratR.mul ratR.one ratR.one) (ratR.mul l (ratR.add ratR.one (ratR.neg w)))) (ratR.mul (ratR.mul l l) z)) (ratR.neg (ratR.mul (ratR.mul l l) ratR.one)) =
      ratR.add (ratR.add (ratR.add l l) (ratR.neg (ratR.mul (ratR.mul l l) (ratR.add ratR.one (ratR.neg z))))) (ratR.neg (ratR.mul l (ratR.add ratR.one w))) := by lib_ring
  rw [e2, hl] at p
  exact of_cert ratR ratO _ _ _ p rfl

/-! ## the count for centres at distance 4 η -/

section
variable (η h : Q) (a : Nat) (h0 : ratO.le ratR.zero h) (g : Ah η h a) (e0 : Pos ratR ratO η) (hη : ratO.le h η)
variable (p q N : Nat) (μ : Q) (m0 : ratO.le ratR.zero μ) (m2 : ratO.le (ratR.add μ μ) ratR.one) (em : ratR.mul μ (cN ratR q) = cN ratR p) (hpq : p ≤ q) (eN : a * 8 = q * N)
variable (x : Q) (hx : ab ratR ratO x (D4 η))

include hx in
theorem X0 : ratO.le ratR.zero (Xc η x) ∧ ratO.le ratR.zero (ratR.add (D8 η) (ratR.neg (Xc η x))) := by
  constructor
  · refine ratO.le_trans _ _ _ (to_sub ratR ratO _ _ hx.2) (R2aAbs.leq ratR ratO _ _ ?_)
    unfold Xc D4
    lib_ring
  · refine ratO.le_trans _ _ _ (to_sub ratR ratO _ _ hx.1) (R2aAbs.leq ratR ratO _ _ ?_)
    unfold Xc D8 D4
    lib_ring

include m0 m2 hx in
/-- μ X ≤ 4 η and μ (8 η − X) ≤ 4 η -/
theorem X4 : ratO.le (ratR.mul μ (Xc η x)) (D4 η) ∧ ratO.le (ratR.mul μ (ratR.add (D8 η) (ratR.neg (Xc η x)))) (D4 η) := by
  have k := X0 η x hx
  have w := to_sub ratR ratO _ _ m2
  have d8 : D8 η = ratR.add (D4 η) (D4 η) := rfl
  have n8 : ratO.le ratR.zero (D4 η) := RadMom.ab_nn ratR ratO _ _ hx
  have a1 := ratO.mul_nonneg _ _ m0 k.1
  have a2 := ratO.mul_nonneg _ _ m0 k.2
  have a3 := ratO.mul_nonneg _ _ w n8
  rw [d8] at a2 ⊢
  generalize Xc η x = X at a1 a2 ⊢
  exact ⟨of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ a2 a3) (by lib_ring), of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ a1 a3) (by lib_ring)⟩

theorem d46 (n0 : ratO.le ratR.zero η) : ratO.le (D4 η) (D6 η) := by
  unfold D4 D6
  exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ n0 n0) (by lib_ring)
theorem d68 (n0 : ratO.le ratR.zero η) : ratO.le (D6 η) (D8 η) := by
  unfold D6 D8
  exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ n0 n0) (by lib_ring)

include h0 g e0 m0 m2 em eN hx in
theorem sxW (i : Nat) (hi : i < p * N) : ab ratR ratO (pt h (ratR.mul μ (Xc η x)) i) (D6 η) := by
  have b := ih h h0 i _ (Nat.le_of_lt hi)
  rw [cpN η h a g p q N μ em eN] at b
  have k := X4 η μ m0 m2 x hx
  refine RadMom.ab_le ratR ratO _ _ _ ?_ (d46 η e0.1)
  unfold pt
  generalize ratR.mul (cN ratR i) h = y at b ⊢
  constructor
  · exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ b.2) (to_sub ratR ratO _ _ k.2)) (by lib_ring)
  · exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ b.1 (to_sub ratR ratO _ _ k.1)) (by lib_ring)

include h0 g e0 hη m0 m2 em hpq eN hx in
theorem nxW : ∃ t r, t + p * N + r = a * 4 + a * 4 + a * 6 ∧ Nx h (D8 η) (ratR.mul μ (Xc η x)) (D6 η) t (p * N) h := by
  have n0 := e0.1
  have k := X4 η μ m0 m2 x hx
  obtain ⟨t, ht, hc⟩ := fl h h0 (ratR.add (D6 η) (ratR.neg (ratR.mul μ (Xc η x)))) (to_sub ratR ratO _ _ (ratO.le_trans _ _ _ k.1 (d46 η n0))) (a * 6) (by
      rw [c6 η h a g]
      refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ m0 (X0 η x hx).1) ?_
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
  have s := sxW η h a h0 g e0 p q N μ m0 m2 em eN x hx
  have d2 : ratO.le (ratR.add h (D6 η)) (D8 η) := by
    unfold D6 D8
    exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ hη) n0) (by lib_ring)
  refine ⟨t, r1 + r2, er, c, fun i hi => RadMom.ab_le ratR ratO _ _ _ (s i hi) (d68 η n0), fun i hi => ?_⟩
  have e : pt h (D6 η) (t + i) = ratR.add (ratR.add (ratR.add (ratR.mul (cN ratR t) h) (ratR.mul μ (Xc η x))) (ratR.neg (D6 η))) (pt h (ratR.mul μ (Xc η x)) i) := by
    unfold pt
    rw [SU2Char.cN_add]
    lib_ring
  rw [e]
  exact RadMom.ab_le ratR ratO _ _ _ (RadMom.ab_add ratR ratO _ _ _ _ c (s i hi)) d2

include h0 g e0 m0 m2 em eN hx in
theorem blW : Bl (fun i => ratR.mul μ (pt h (Xc η x) i)) (pt h (ratR.mul μ (Xc η x))) (ratR.add (ratR.mul (cN ratR p) h) ratR.zero) (D8 η) p q N := by
  refine wd h (D8 η) h0 μ m0 p q N em (Xc η x) (fun j hj i hi => ?_) (fun j hj k hk => RadMom.ab_le ratR ratO _ _ _ (sxW η h a h0 g e0 p q N μ m0 m2 em eN x hx _ (ix hj hk)) (d68 η e0.1))
  have l := ix hj hi
  rw [← eN] at l
  have b := ih h h0 _ _ (Nat.le_of_lt l)
  rw [c8 η h a g] at b
  have k := X0 η x hx
  have v : ab ratR ratO (pt h (Xc η x) (q * j + i)) (D8 η) := by
    have b2 : ratO.le (ratR.mul (cN ratR (q * j + i)) h) (D8 η) := b.2
    unfold pt
    generalize ratR.mul (cN ratR (q * j + i)) h = y at b b2 ⊢
    exact ⟨of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ b2) k.1) (by lib_ring), of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ b.1 k.2) (by lib_ring)⟩
  have d0 := RadMom.ab_nn ratR ratO _ _ v
  have m1 : ratO.le μ ratR.one := of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ m2) m0) (by lib_ring)
  exact RadMom.ab_le ratR ratO _ _ _ (RadMom.ab_mul ratR ratO _ _ _ m0 v) (of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ m1) d0) (by lib_ring))
end

theorem cnt_w (M : Nat) (η δ μ : Q) (p q : Nat) (e0 : Pos ratR ratO η) (d0 : Pos ratR ratO δ) (m0 : ratO.le ratR.zero μ) (m2 : ratO.le (ratR.add μ μ) ratR.one)
    (em : ratR.mul μ (cN ratR q) = cN ratR p) (hp : 1 ≤ p) (hpq : p ≤ q)
    (h3 : ratO.le (ratR.add (ratR.add (ratR.mul (D8 η) (D8 η)) (ratR.mul (D8 η) (D8 η))) (ratR.mul (D8 η) (D8 η))) ratR.one) (hM : Gd η δ M) :
    ∃ s, Pos ratR ratO s ∧ ∀ (h : Q) (a N : Nat), ratO.le ratR.zero h → Ah η h a → ratO.le h η → a * 8 = q * N → ratO.le (ratR.mul (cN ratR p) h) s →
      ∀ x1 x2 x3, ab ratR ratO x1 (D4 η) → ab ratR ratO x2 (D4 η) → ab ratR ratO x3 (D4 η) →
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
  have l2 : p * N ≤ (4 * p + 4) * (a * 2) := Nat.le_trans (Nat.mul_le_mul_right N hpq) (Nat.le_trans (Nat.le_of_eq (eN.symm.trans (show a * 8 = 4 * (a * 2) by lib_nat))) c4')
  have l3 : p * (q * N) ≤ (4 * p + 4) * (a * 2) := by
    rw [← eN]
    exact Nat.le_trans (Nat.le_of_eq (show p * (a * 8) = 4 * p * (a * 2) by lib_nat)) (Nat.mul_le_mul_right _ (Nat.le_add_right (4 * p) 4))
  have z : ratR.add (ratR.mul (cN ratR p) h) ratR.zero = ratR.mul (cN ratR p) h := by lib_ring
  have s1 := hs h h0 hs' _ _ l2
  have s2 := hs (ratR.add (ratR.mul (cN ratR p) h) ratR.zero) (by
    rw [z]
    exact ratO.mul_nonneg _ _ (cn_nn p) h0) (by
    rw [z]
    exact hh) _ _ l3
  have hs3 := hM _ _ (Nat.le_of_eq (show a * 4 + a * 4 + a * 6 = 7 * (a * 2) by lib_nat))
  obtain ⟨t1, r1, e1, w1⟩ := nxW η h a h0 g e0 hη p q N μ m0 m2 em hpq eN x1 k1
  obtain ⟨t2, r2, e2, w2⟩ := nxW η h a h0 g e0 hη p q N μ m0 m2 em hpq eN x2 k2
  obtain ⟨t3, r3, e3, w3⟩ := nxW η h a h0 g e0 hη p q N μ m0 m2 em hpq eN x3 k3
  have m := up (M + M) h (D8 η) h3 h0 μ m0 p q N em (Xc η x1) (Xc η x2) (Xc η x3) (D6 η) (D6 η) (D6 η) h h0 t1 t2 t3 r1 r2 r3 _ e1 e2 e3
    (blW η h a h0 g e0 p q N μ m0 m2 em eN x1 k1) (blW η h a h0 g e0 p q N μ m0 m2 em eN x2 k2) (blW η h a h0 g e0 p q N μ m0 m2 em eN x3 k3) w1 w2 w3 (fun _ _ _ => pw_even _ M)
  have lo : ratO.le (bt η a M) (Rf η h a (M + M)) := rf_lo η h a h0 g e0 h3 M
  have b0 : ratO.le ratR.zero (bt η a M) := by
    have z := (pw_m (Bq η) (Bq η) (B0 η e0 h3).1 (ratO.le_refl _) (M + M)).2
    have c := cn_nn (a * 2)
    exact ratO.mul_nonneg _ _ c (ratO.mul_nonneg _ _ c (ratO.mul_nonneg _ _ c z))
  have tl := rf_up η h a h0 g e0 h3 M δ d0.1 hs3
  have l := MeasLoss.ml _ _ _ d0.1 lo
  have v : ∀ E, ratR.mul (vo p q N) (ratR.mul (vo p q N) (ratR.mul (vo p q N) E)) = cu (p * (q * N)) E := fun E => by
    unfold vo cu
    rw [SU2CharExp.cN_mul, SU2CharExp.cN_mul]
  rw [v, ← eN] at m
  rw [← eN] at s2
  refine ratO.le_trans _ _ _ m ?_
  have f1 := cu_mo q _ _ (ratO.add_le_add _ _ _ _ tl (ratO.le_trans _ _ _ s1 l))
  have f2 := ratO.le_trans _ _ _ (ratO.le_trans _ _ _ s2 l) (le_cu q (Nat.le_trans hp hpq) _ (ratO.mul_nonneg _ _ d0.1 (ratO.le_trans _ _ _ b0 lo)))
  refine ratO.le_trans _ _ _ (ratO.add_le_add _ _ _ _ f1 f2) (R2aAbs.leq ratR ratO _ _ ?_)
  rw [cu_ad]
  refine congrArg (cu q) ?_
  lib_ring

/-- **the count at every point of the group** -/
theorem far (M : Nat) (η δ μ l : Q) (p q : Nat) (e0 : Pos ratR ratO η) (d0 : Pos ratR ratO δ) (m0 : ratO.le ratR.zero μ)
    (m1 : ratO.le (ratR.mul μ (ratR.add ratR.one (rr η))) ratR.one) (em : ratR.mul μ (cN ratR q) = cN ratR p) (hp : 1 ≤ p) (hpq : p ≤ q)
    (hl : ratR.add l l = ratR.one) (l0 : ratO.le ratR.zero l)
    (h3 : ratO.le (ratR.add (ratR.add (ratR.mul (D8 η) (D8 η)) (ratR.mul (D8 η) (D8 η))) (ratR.mul (D8 η) (D8 η))) ratR.one) (hM : Gd η δ M) :
    ∃ s, Pos ratR ratO s ∧ ∀ (h : Q) (a N : Nat), ratO.le ratR.zero h → Ah η h a → ratO.le h η → a * 8 = (2 * q) * N → ratO.le (ratR.mul (cN ratR p) h) s →
      ∀ x : H4 Q, qn ratR x = ratR.one →
        ratO.le (cu p (GridCmp.s3 ratR (fun b c d => PolyCut.pw ratR (ha l (gp η h b c d) x) (M + M)) (a * 8)))
          (cu (2 * q) (ratR.mul (ratR.add ratR.one (ratR.add δ (ratR.add δ δ))) (Rf η h a (M + M)))) := by
  have r0 : ratO.le ratR.zero (rr η) := by
    have s := SphPos.sq0 (D4 η)
    exact nn_add ratR ratO _ _ (nn_add ratR ratO _ _ s s) s
  have m2 : ratO.le μ ratR.one := of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ m1) (ratO.mul_nonneg _ _ m0 r0)) (by
    generalize rr η = r
    lib_ring)
  have lm : ratO.le (ratR.add (ratR.mul l μ) (ratR.mul l μ)) ratR.one := by
    have e : ratR.add (ratR.mul l μ) (ratR.mul l μ) = ratR.mul (ratR.add l l) μ := by lib_ring
    rw [e, hl, ratR.one_mul]
    exact m2
  have em' : ratR.mul (ratR.mul l μ) (cN ratR (2 * q)) = cN ratR p := by
    have e2 : cN ratR 2 = ratR.add ratR.one ratR.one := by decide
    rw [SU2CharExp.cN_mul, e2, ← em]
    have e : ratR.mul (ratR.mul l μ) (ratR.mul (ratR.add ratR.one ratR.one) (cN ratR q)) = ratR.mul (ratR.add l l) (ratR.mul μ (cN ratR q)) := by lib_ring
    rw [e, hl, ratR.one_mul]
  obtain ⟨s, s0, H⟩ := cnt_w M η δ (ratR.mul l μ) p (2 * q) e0 d0 (ratO.mul_nonneg _ _ l0 m0) lm em' hp (Nat.le_trans hpq (Nat.le_mul_of_pos_left q (by decide))) h3 hM
  refine ⟨s, s0, fun h a N h0 g hη eN hh x ux => ?_⟩
  have a0 : 0 < a * 8 := by
    cases a with
    | zero =>
      have z : ratR.mul ratR.zero h = η := g
      exact absurd (z.symm.trans (show ratR.mul ratR.zero h = ratR.zero by lib_ring)) e0.2
    | succ a => exact Nat.mul_pos (Nat.zero_lt_succ a) (by decide)
  obtain ⟨b0, c0, d0', hb, hc, hd, best⟩ := mx3 (a * 8) a0 (fun b c d => S ratR (gp η h b c d) x)
  have w := gv_ab η h a h0 g
  refine ratO.le_trans _ _ _ (cu_mo p _ _ ?_) (H h a N h0 g hη eN hh _ _ _ (w b0 hb) (w c0 hc) (w d0' hd))
  refine s3_mo ratR ratO _ _ _ (fun i j k hi hj hk => ?_)
  have ps := sv_pos (gv η h i j k)
  have ps' := sv_pos (gv η h b0 c0 d0')
  have far1 : ∀ i b, i < a * 8 → b < a * 8 → ab ratR ratO (ratR.add (pt h (D4 η) i) (ratR.neg (pt h (D4 η) b))) (D8 η) := fun i b hi hb => by
    have y1 := w i hi
    have y2 := w b hb
    have e : D8 η = ratR.add (D4 η) (D4 η) := rfl
    rw [e]
    generalize pt h (D4 η) i = z1 at y1 ⊢
    generalize pt h (D4 η) b = z2 at y2 ⊢
    exact ⟨of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ y1.1) (to_sub ratR ratO _ _ y2.2)) (by lib_ring),
      of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ y1.2) (to_sub ratR ratO _ _ y2.1)) (by lib_ring)⟩
  have n1' : ratO.le (nr ratR (df ratR (gv η h i j k) (gv η h b0 c0 d0'))) ratR.one :=
    ratO.le_trans _ _ _ (nr_le _ (D8 η) (far1 i b0 hi hb) (far1 j c0 hj hc) (far1 k d0' hk hd)) h3
  have t : ratO.le (PolyCut.pw ratR (ha l (gp η h i j k) (gp η h b0 c0 d0')) 1) (bp 1 (ratR.mul μ (ratR.add (pt h (D4 η) i) (ratR.neg (pt h (D4 η) b0))))
      (ratR.mul μ (ratR.add (pt h (D4 η) j) (ratR.neg (pt h (D4 η) c0)))) (ratR.mul μ (ratR.add (pt h (D4 η) k) (ratR.neg (pt h (D4 η) d0'))))) :=
    in_up l hl (gv η h i j k) (gv η h b0 c0 d0') _ _ (SphPos.inv_pos _ ps).1 (SphPos.inv_pos _ ps').1 (LibRat.mul_invQ _ ps.2) (LibRat.mul_invQ _ ps'.2) n1' 1 (rr η) μ
      (nr_le _ (D4 η) (w i hi) (w j hj) (w k hk)) (nr_le _ (D4 η) (w b0 hb) (w c0 hc) (w d0' hd)) m0 m1
  rw [ed, ed, ed] at t
  have o : ∀ y, PolyCut.pw ratR y 1 = y := fun y => by
    show ratR.mul y ratR.one = y
    lib_ring
  unfold bp at t
  rw [o, o] at t
  have f := ha_far l hl l0 (gp η h i j k) (gp η h b0 c0 d0') x (gp_un η h i j k) (gp_un η h b0 c0 d0') ux (best i j k hi hj hk) _ _ _ t
  have as : ∀ y, ratR.mul l (ratR.mul μ y) = ratR.mul (ratR.mul l μ) y := fun y => by lib_ring
  rw [as, as, as] at f
  exact (pw_m _ _ (ha_01 l hl l0 (gp η h i j k) x (gp_un η h i j k) ux).1 f (M + M)).1

end GridFar
#print axioms GridFar.mx
#print axioms GridFar.mx3
#print axioms GridFar.tri_g
#print axioms GridFar.ga_l
#print axioms GridFar.ha_far
#print axioms GridFar.X0
#print axioms GridFar.X4
#print axioms GridFar.d46
#print axioms GridFar.d68
#print axioms GridFar.sxW
#print axioms GridFar.nxW
#print axioms GridFar.blW
#print axioms GridFar.cnt_w
#print axioms GridFar.far
