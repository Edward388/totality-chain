/-
  ym/ScalRat — T45, CL1-b3 (Band0, region of BandP, step 47m-15ai): the ratio of the Gaussian constants of the periodic and the antiperiodic scalar box, without error.
    mode_b   ym/RingAnti.mode with the bound |s_t| ≤ 2 of the shift, which does not depend on the mass
    hC       so the shift of the field raises |f|² at most by the factor 2 + 8 (N + 1), whatever the modes are
    small    the error of the modes can be chosen after all other numbers
    ratio    **k₁² pd(antiperiodic) ≤ 4 (k₂ (1 + c))² pd(periodic)** for the form |∂_t f|² + (slice form with any twists) + μ |f|² on a box of time N + 1 = 2 T,
             c (2T)² μ ≥ 4; k₁, k₂ depend only on the ratio of the sides, and no modes appear in the statement
  One complex field, that is two real ones.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.ModeRat
import ym.BoxPiv

namespace ScalRat

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open GaussLoss (tw dt fo)
open RingDet (fr vv)
open RingAnti (anti first)
open OrthSys HalfOb RingForm RingMode AddRing
open NumSys (Nm' nj uu)
open PivAdd (PD pd)
open PivFun (Is su mf)
open ModeSum (am pot bx mo Good su_ext su_add su_mul su_nn)
open BoxPiv (pf af mt nn su_le su_blk)
open ModeRat (o1 mk k1 k2 du)

theorem vv_mo (m : Q) (hm : ratO.le ratR.zero m) (t : Nat) : ∀ M, t ≤ M → ratO.le (vv ratR (ratR.add (tw ratR) m) t) (vv ratR (ratR.add (tw ratR) m) M)
  | 0, h => by
    rw [Nat.le_antisymm h (Nat.zero_le t)]
    exact ratO.le_refl _
  | M + 1, h => by
    cases Nat.lt_or_ge t (M + 1) with
    | inl l =>
      have a := vv_mo m hm t M (Nat.le_of_lt_succ l)
      have b := ratO.le_trans _ _ _ o1 (RingPos.vv_up m hm M).1
      exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ a) b) (by lib_ring)
    | inr l =>
      rw [Nat.le_antisymm h l]
      exact ratO.le_refl _

/-- **one mode, with the bound of the shift** -/
theorem mode_b (m : Q) (hm : ratO.le ratR.zero m) (N : Nat) (e : Q) (e0 : ratO.le ratR.zero e) (he : ratR.mul (dt ratR m (N + 1)) e = ratR.one) :
    ∃ (s : Nat → Q) (w d : Q), s 0 = ratR.zero ∧ s (N + 1) = ratR.neg (tw ratR) ∧ (∀ t, t ≤ N + 1 → RadMom.ab ratR ratO (s t) (tw ratR)) ∧ ratO.le ratR.zero w ∧ ratO.le ratR.zero d ∧ ratR.mul w d = ratR.mul (GaussLoss.fo ratR) e ∧ ∀ a : Nat → Q, a (N + 1) = a 0 →
      ratR.add (a (N + 1)) (ratR.mul (a 0) (s (N + 1))) = ratR.neg (a 0) ∧
      fr ratR m (fun t => ratR.add (a t) (ratR.mul (a 0) (s t))) N = ratR.add (fr ratR m a N) (ratR.mul w (ratR.mul (a 0) (a 0))) ∧
      ratO.le (ratR.mul (a 0) (a 0)) (ratR.mul d (fr ratR m a N)) := by
  obtain ⟨r, hr'⟩ := RingPos.exist m hm
  obtain ⟨hr, r0⟩ := hr' N
  have vn := (RingPos.vv_up m hm (N + 1)).2
  have hs0 : ratR.mul (ratR.neg (ratR.mul (tw ratR) (r (N + 1)))) (vv ratR (ratR.add (tw ratR) m) 0) = ratR.zero := by
    show ratR.mul (ratR.neg (ratR.mul (tw ratR) (r (N + 1)))) ratR.zero = ratR.zero
    generalize r (N + 1) = y
    lib_ring
  have hs : ∀ t, ratR.mul (ratR.neg (ratR.mul (tw ratR) (r (N + 1)))) (vv ratR (ratR.add (tw ratR) m) (t + 2)) =
      ratR.add (ratR.mul (ratR.add (tw ratR) m) (ratR.mul (ratR.neg (ratR.mul (tw ratR) (r (N + 1)))) (vv ratR (ratR.add (tw ratR) m) (t + 1))))
        (ratR.neg (ratR.mul (ratR.neg (ratR.mul (tw ratR) (r (N + 1)))) (vv ratR (ratR.add (tw ratR) m) t))) := fun t => by
    show ratR.mul _ (ratR.add (ratR.mul (ratR.add (tw ratR) m) (vv ratR (ratR.add (tw ratR) m) (t + 1))) (ratR.neg (vv ratR (ratR.add (tw ratR) m) t))) = _
    generalize vv ratR (ratR.add (tw ratR) m) (t + 1) = x1
    generalize vv ratR (ratR.add (tw ratR) m) t = x0
    generalize r (N + 1) = y
    generalize tw ratR = z
    lib_ring
  have h2 : ratR.mul (ratR.neg (ratR.mul (tw ratR) (r (N + 1)))) (vv ratR (ratR.add (tw ratR) m) (N + 1)) = ratR.neg (tw ratR) := by
    have q : ratR.mul (ratR.neg (ratR.mul (tw ratR) (r (N + 1)))) (vv ratR (ratR.add (tw ratR) m) (N + 1)) = ratR.neg (ratR.mul (tw ratR) (ratR.mul (vv ratR (ratR.add (tw ratR) m) (N + 1)) (r (N + 1)))) := by
      generalize vv ratR (ratR.add (tw ratR) m) (N + 1) = x1
      generalize r (N + 1) = y
      generalize tw ratR = z
      lib_ring
    rw [q, hr]
    generalize tw ratR = z
    lib_ring
  have sb : ∀ t, t ≤ N + 1 → RadMom.ab ratR ratO (ratR.mul (ratR.neg (ratR.mul (tw ratR) (r (N + 1)))) (vv ratR (ratR.add (tw ratR) m) t)) (tw ratR) := fun t ht => by
    have t0 : ratO.le ratR.zero (tw ratR) := nn_add ratR ratO _ _ (GaussPos.one_nn ratR ratO) (GaussPos.one_nn ratR ratO)
    have tr := ratO.mul_nonneg _ _ t0 r0
    have a := ratO.mul_nonneg _ _ tr (RingPos.vv_up m hm t).2
    have b := ratO.mul_nonneg _ _ tr (to_sub ratR ratO _ _ (vv_mo m hm t (N + 1) ht))
    constructor
    · refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ a t0) ?_
      generalize vv ratR (ratR.add (tw ratR) m) t = x
      lib_ring
    · refine of_cert ratR ratO _ _ _ b ?_
      refine Eq.trans (b := ratR.add (ratR.neg (ratR.mul (ratR.neg (ratR.mul (tw ratR) (r (N + 1)))) (vv ratR (ratR.add (tw ratR) m) (N + 1)))) (ratR.mul (ratR.neg (ratR.mul (tw ratR) (r (N + 1)))) (vv ratR (ratR.add (tw ratR) m) t))) ?_ ?_
      · rw [h2]
        lib_ring
      · lib_ring
  refine ⟨fun t => ratR.mul (ratR.neg (ratR.mul (tw ratR) (r (N + 1)))) (vv ratR (ratR.add (tw ratR) m) t), ratR.mul (GaussLoss.fo ratR) (r (N + 1)), ratR.mul (vv ratR (ratR.add (tw ratR) m) (N + 1)) e, hs0, h2, sb,
    ratO.mul_nonneg _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (GaussPos.one_nn ratR ratO) (GaussPos.one_nn ratR ratO)) (nn_add ratR ratO _ _ (GaussPos.one_nn ratR ratO) (GaussPos.one_nn ratR ratO))) r0, ratO.mul_nonneg _ _ vn e0, ?_, fun a hp => ?_⟩
  · have q : ratR.mul (ratR.mul (GaussLoss.fo ratR) (r (N + 1))) (ratR.mul (vv ratR (ratR.add (tw ratR) m) (N + 1)) e) = ratR.mul (GaussLoss.fo ratR) (ratR.mul (ratR.mul (vv ratR (ratR.add (tw ratR) m) (N + 1)) (r (N + 1))) e) := by
      generalize vv ratR (ratR.add (tw ratR) m) (N + 1) = x1
      generalize r (N + 1) = y
      generalize GaussLoss.fo ratR = z
      lib_ring
    rw [q, hr, ratR.one_mul]
  · obtain ⟨p1, p2⟩ := anti m a (fun t => ratR.mul (ratR.neg (ratR.mul (tw ratR) (r (N + 1)))) (vv ratR (ratR.add (tw ratR) m) t)) hs0 hs N h2 hp
    refine ⟨p2, p1.trans ?_, ?_⟩
    · show ratR.add _ (ratR.mul (ratR.neg (ratR.mul (tw ratR) (ratR.mul (ratR.neg (ratR.mul (tw ratR) (r (N + 1)))) ratR.one))) (ratR.mul (a 0) (a 0))) = _
      generalize fr ratR m a N = F
      generalize r (N + 1) = y
      generalize a 0 = z
      unfold GaussLoss.fo tw
      lib_ring
    · have f := ratO.mul_nonneg _ _ e0 (to_sub ratR ratO _ _ (first m hm N a hp))
      refine of_cert ratR ratO _ _ _ f ?_
      generalize vv ratR (ratR.add (tw ratR) m) (N + 1) = V
      generalize fr ratR m a N = F
      generalize a 0 = z
      have q : ratR.mul e (ratR.add (ratR.mul V F) (ratR.neg (ratR.mul (dt ratR m (N + 1)) (ratR.mul z z)))) = ratR.add (ratR.mul (ratR.mul V e) F) (ratR.neg (ratR.mul (ratR.mul (dt ratR m (N + 1)) e) (ratR.mul z z))) := by
        generalize dt ratR m (N + 1) = D
        lib_ring
      rw [q, he]
      lib_ring

/-! ## products -/

theorem pr_le (f g : Nat → Q) : ∀ n, (∀ i, i < n → ratO.le ratR.zero (f i) ∧ ratO.le (f i) (g i)) → ratO.le ratR.zero (PivGau.pr f n) ∧ ratO.le (PivGau.pr f n) (PivGau.pr g n)
  | 0, _ => ⟨o1, ratO.le_refl _⟩
  | n + 1, h => by
    obtain ⟨a, b⟩ := pr_le f g n (fun i hi => h i (Nat.lt_succ_of_lt hi))
    obtain ⟨c, d⟩ := h n (Nat.lt_succ_self n)
    exact ⟨ratO.mul_nonneg _ _ c a, TwGroup.mul2 ratR ratO _ _ _ _ c a d b⟩

theorem pr_ext (f g : Nat → Q) : ∀ n, (∀ i, i < n → f i = g i) → PivGau.pr f n = PivGau.pr g n
  | 0, _ => rfl
  | n + 1, h => by
    show ratR.mul (f n) (PivGau.pr f n) = ratR.mul (g n) (PivGau.pr g n)
    rw [h n (Nat.lt_succ_self n), pr_ext f g n (fun i hi => h i (Nat.lt_succ_of_lt hi))]

theorem pr_mul (f g : Nat → Q) : ∀ n, PivGau.pr (fun i => ratR.mul (f i) (g i)) n = ratR.mul (PivGau.pr f n) (PivGau.pr g n)
  | 0 => (ratR.one_mul _).symm
  | n + 1 => by
    show ratR.mul (ratR.mul (f n) (g n)) (PivGau.pr (fun i => ratR.mul (f i) (g i)) n) = ratR.mul (ratR.mul (f n) (PivGau.pr f n)) (ratR.mul (g n) (PivGau.pr g n))
    rw [pr_mul f g n]
    lib_ring

theorem pr_pos (f : Nat → Q) : ∀ n, (∀ i, i < n → YMChain.Pos ratR ratO (f i)) → YMChain.Pos ratR ratO (PivGau.pr f n)
  | 0, _ => HomPos.pos_ge _ (ratO.le_refl _)
  | n + 1, h => HomPos.pos_mul _ _ (h n (Nat.lt_succ_self n)) (pr_pos f n (fun i hi => h i (Nat.lt_succ_of_lt hi)))

/-- 2^M − 1 -/
def cc : Nat → Q
  | 0 => ratR.zero
  | M + 1 => ratR.add (ratR.add (cc M) (cc M)) ratR.one

theorem cc_nn : ∀ M, ratO.le ratR.zero (cc M)
  | 0 => ratO.le_refl _
  | M + 1 => nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (cc_nn M) (cc_nn M)) o1

theorem pc_le (x : Q) (x0 : ratO.le ratR.zero x) (x1 : ratO.le x ratR.one) : ∀ M, ratO.le (PivGau.pc (ratR.add ratR.one x) M) (ratR.add ratR.one (ratR.mul (cc M) x))
  | 0 => R2aAbs.leq ratR ratO _ _ (by
    show ratR.one = ratR.add ratR.one (ratR.mul ratR.zero x)
    lib_ring)
  | M + 1 => by
    have a := ratO.mul_nonneg _ _ (nn_add ratR ratO _ _ o1 x0) (to_sub ratR ratO _ _ (pc_le x x0 x1 M))
    have b := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (cc_nn M) x0) (to_sub ratR ratO _ _ x1)
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ a b) ?_
    show ratR.add (ratR.add ratR.one (ratR.mul (ratR.add (ratR.add (cc M) (cc M)) ratR.one) x)) (ratR.neg (ratR.mul (ratR.add ratR.one x) (PivGau.pc (ratR.add ratR.one x) M))) = _
    generalize PivGau.pc (ratR.add ratR.one x) M = z
    generalize cc M = y
    lib_ring

/-- **a factor so near to 1 that its power stays below 2** -/
theorem root2 (M : Nat) : ∃ x0, YMChain.Pos ratR ratO x0 ∧ ∀ x, ratO.le ratR.zero x → ratO.le x x0 → ratO.le (PivGau.pc (ratR.add ratR.one x) M) (tw ratR) := by
  have p : YMChain.Pos ratR ratO (ratR.add ratR.one (cc M)) := HomPos.pos_ge _ (of_cert ratR ratO _ _ _ (cc_nn M) (by lib_ring))
  have i := SphPos.inv_pos _ p
  have e : ratR.mul (ratR.add ratR.one (cc M)) (invQ (ratR.add ratR.one (cc M))) = ratR.one := mul_invQ _ p.2
  refine ⟨_, i, fun x x0 hx => ?_⟩
  generalize invQ (ratR.add ratR.one (cc M)) = q at i e hx
  have q1 : ratO.le q ratR.one := of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (cc_nn M) i.1) (by
    refine Eq.trans (b := ratR.add (ratR.mul (ratR.add ratR.one (cc M)) q) (ratR.neg q)) ?_ (by lib_ring)
    rw [e])
  refine ratO.le_trans _ _ _ (pc_le x x0 (ratO.le_trans _ _ _ hx q1) M) ?_
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ (cc_nn M) (to_sub ratR ratO _ _ hx)) i.1) ?_
  refine Eq.trans (b := ratR.add (ratR.mul (ratR.add ratR.one (cc M)) q) (ratR.neg (ratR.mul (cc M) x))) ?_ (by lib_ring)
  rw [e]
  unfold tw
  lib_ring

theorem su_c (z : Q) : ∀ n, su n (fun _ => z) = ratR.mul (SU2Char.cN ratR n) z
  | 0 => by
    show ratR.zero = ratR.mul ratR.zero z
    lib_ring
  | n + 1 => by
    show ratR.add z (su n (fun _ => z)) = ratR.mul (ratR.add ratR.one (SU2Char.cN ratR n)) z
    rw [su_c z n]
    lib_ring

/-! ## the shift -/

section
variable (V N : Nat) (u : Nat → Nat → Q) (ρ : Nat → Q)
  (P : ∀ g : Nat → Q, su V (fun y => ratR.mul (g y) (g y)) = su V (fun k => ratR.mul (ρ k) (ratR.mul (am V u k g) (am V u k g))))
  (Or : ∀ (c : Nat → Q) (j : Nat), j < V → am V u j (fun y => su V (fun k => ratR.mul (ratR.mul (ρ k) (c k)) (u k y))) = c j)
  (hρ : ∀ k, k < V → ratO.le ratR.zero (ρ k))
  (s : Nat → Nat → Q) (s0 : ∀ k, k < V → s k 0 = ratR.zero) (sb : ∀ k, k < V → ∀ t, t ≤ N + 1 → RadMom.ab ratR ratO (s k t) (tw ratR))

/-- the factor -/
def Cf : Q := ratR.add (tw ratR) (ratR.mul (SU2Char.cN ratR (N + 1)) (ratR.add (fo ratR) (fo ratR)))

theorem Cf_nn : ratO.le ratR.zero (Cf N) := by
  have t0 : ratO.le ratR.zero (tw ratR) := nn_add ratR ratO _ _ o1 o1
  have f0 : ratO.le ratR.zero (fo ratR) := nn_add ratR ratO _ _ t0 t0
  exact nn_add ratR ratO _ _ t0 (ratO.mul_nonneg _ _ (SU2CharExp.cN_nn ratR ratO o1 (N + 1)) (nn_add ratR ratO _ _ f0 f0))

include P Or hρ s0 sb in
/-- **the shift is bounded, whatever the modes are** -/
theorem hC (f : Nat → Q) : ratO.le (su (V * (N + 1)) (fun i => ratR.mul (mf (mt V u ρ s) f i) (mf (mt V u ρ s) f i))) (ratR.mul (Cf N) (su (V * (N + 1)) (fun i => ratR.mul (f i) (f i)))) := by
  have E0 : ∀ g : Nat → Q, ratO.le ratR.zero (su V (fun y => ratR.mul (g y) (g y))) := fun g => su_nn V _ (fun y _ => TwistGap.sq0 ratR ratO _)
  have a : ∀ t, t < N + 1 → ratO.le (su V (fun y => ratR.mul (mf (mt V u ρ s) f (V * t + y)) (mf (mt V u ρ s) f (V * t + y))))
      (ratR.add (ratR.mul (tw ratR) (su V (fun y => ratR.mul (f (V * t + y)) (f (V * t + y))))) (ratR.mul (ratR.add (fo ratR) (fo ratR)) (su V (fun y => ratR.mul (pf V N f 0 y) (pf V N f 0 y))))) := fun t ht => by
    have e1 : su V (fun y => ratR.mul (mf (mt V u ρ s) f (V * t + y)) (mf (mt V u ρ s) f (V * t + y))) = su V (fun y => ratR.mul (mo V u ρ s (pf V N f) t y) (mo V u ρ s (pf V N f) t y)) :=
      su_ext V _ _ (fun y hy => by rw [BoxPiv.mf_mo V N u ρ s s0 f t y ht hy])
    have e2 : su V (fun y => ratR.mul (f (V * t + y)) (f (V * t + y))) = su V (fun k => ratR.mul (ρ k) (ratR.mul (am V u k (pf V N f t)) (am V u k (pf V N f t)))) := by
      rw [← P (pf V N f t), BoxPiv.pf_t V N f t ht]
    rw [e1, P (mo V u ρ s (pf V N f) t), e2, P (pf V N f 0), ← su_mul, ← su_mul, ← su_add]
    refine su_le V _ _ (fun k hk => ?_)
    have sh : am V u k (mo V u ρ s (pf V N f) t) = ratR.add (am V u k (pf V N f t)) (ratR.mul (am V u k (pf V N f 0)) (s k t)) := ModeSum.shift V u ρ Or s (pf V N f) t k hk
    rw [sh]
    obtain ⟨p, q⟩ := sb k hk t (Nat.le_of_lt ht)
    have r := hρ k hk
    -- s² ≤ 4
    have s4 : ratO.le (ratR.mul (s k t) (s k t)) (fo ratR) := of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ p) (to_sub ratR ratO _ _ q)) (by
      generalize s k t = z
      unfold fo tw
      lib_ring)
    generalize am V u k (pf V N f t) = x
    generalize am V u k (pf V N f 0) = y
    generalize s k t = z at s4 ⊢
    have d1 := ratO.mul_nonneg _ _ r (TwistGap.sq0 ratR ratO (ratR.add x (ratR.neg (ratR.mul y z))))
    have d2 := ratO.mul_nonneg _ _ r (ratO.mul_nonneg _ _ (TwistGap.sq0 ratR ratO y) (to_sub ratR ratO _ _ s4))
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ d1 (nn_add ratR ratO _ _ d2 d2)) ?_
    unfold fo tw
    lib_ring
  rw [su_blk, su_blk]
  refine ratO.le_trans _ _ _ (su_le (N + 1) _ _ a) ?_
  rw [su_add, su_mul, su_c]
  have z : ratO.le (su V (fun y => ratR.mul (pf V N f 0 y) (pf V N f 0 y))) (su (N + 1) (fun t => su V (fun y => ratR.mul (f (V * t + y)) (f (V * t + y))))) := by
    rw [BoxPiv.pf_t V N f 0 (Nat.succ_pos N)]
    exact ModeSum.su_one (N + 1) (fun t => su V (fun y => ratR.mul (f (V * t + y)) (f (V * t + y)))) (fun t _ => E0 (fun y => f (V * t + y))) 0 (Nat.succ_pos N)
  have t0 : ratO.le ratR.zero (tw ratR) := nn_add ratR ratO _ _ o1 o1
  have f0 : ratO.le ratR.zero (fo ratR) := nn_add ratR ratO _ _ t0 t0
  have w := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (SU2CharExp.cN_nn ratR ratO o1 (N + 1)) (nn_add ratR ratO _ _ f0 f0)) (to_sub ratR ratO _ _ z)
  refine of_cert ratR ratO _ _ _ w ?_
  unfold Cf
  generalize su V (fun y => ratR.mul (pf V N f 0 y) (pf V N f 0 y)) = x1
  generalize su (N + 1) (fun t => su V (fun y => ratR.mul (f (V * t + y)) (f (V * t + y)))) = x2
  generalize SU2Char.cN ratR (N + 1) = x3
  lib_ring
end

/-! ## the error of the modes -/

/-- the error is proportional to δ -/
theorem er_l (δ : Q) : ∀ j, er δ j = ratR.mul δ (er ratR.one j)
  | 0 => by
    show ratR.zero = ratR.mul δ ratR.zero
    lib_ring
  | j + 1 => by
    show ratR.add (er δ j) (kp δ) = ratR.mul δ (ratR.add (er ratR.one j) (kp ratR.one))
    rw [er_l δ j]
    unfold kp
    lib_ring

theorem er_nn (δ : Q) (h : ratO.le ratR.zero δ) : ∀ j, ratO.le ratR.zero (er δ j)
  | 0 => ratO.le_refl _
  | j + 1 => by
    have t0 : ratO.le ratR.zero (ratR.add ratR.one ratR.one) := nn_add ratR ratO _ _ o1 o1
    have s0 := nn_add ratR ratO _ _ t0 (nn_add ratR ratO _ _ t0 t0)
    exact nn_add ratR ratO _ _ (er_nn δ h j) (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ t0 (ratO.mul_nonneg _ _ t0 (nn_add ratR ratO _ _ s0 t0))) h)

theorem e3_nn (δ : Q) (h : ratO.le ratR.zero δ) (j : Nat) : ratO.le ratR.zero (RingDir.e3 δ j) := by
  have a := er_nn _ (nn_add ratR ratO _ _ h h) (j + 2)
  exact nn_add ratR ratO _ _ (nn_add ratR ratO _ _ a a) a

theorem e3_l (δ : Q) (j : Nat) : RingDir.e3 δ j = ratR.mul δ (RingDir.e3 ratR.one j) := by
  unfold RingDir.e3
  rw [er_l (ratR.add δ δ), er_l (ratR.add ratR.one ratR.one)]
  lib_ring

theorem small (ε : Q) (hε : YMChain.Pos ratR ratO ε) (j : Nat) : ∃ δ, YMChain.Pos ratR ratO δ ∧ ratO.le (ratR.add δ δ) ratR.one ∧ ratO.le (RingDir.e3 δ j) ε := by
  obtain ⟨h, ph, qh⟩ := GoodPt.hlf ratR.one (HomPos.pos_ge _ (ratO.le_refl _))
  have E : ratO.le ratR.zero (RingDir.e3 ratR.one j) := e3_nn _ o1 j
  have p : YMChain.Pos ratR ratO (ratR.add ratR.one (RingDir.e3 ratR.one j)) := HomPos.pos_ge _ (of_cert ratR ratO _ _ _ E (by lib_ring))
  have i := SphPos.inv_pos _ p
  have e : ratR.mul (ratR.add ratR.one (RingDir.e3 ratR.one j)) (invQ (ratR.add ratR.one (RingDir.e3 ratR.one j))) = ratR.one := mul_invQ _ p.2
  obtain ⟨δ, pδ, d1, d2⟩ := SphPos.qmin h (ratR.mul ε (invQ (ratR.add ratR.one (RingDir.e3 ratR.one j)))) ph (HomPos.pos_mul _ _ hε i)
  refine ⟨δ, pδ, ?_, ?_⟩
  · rw [← qh]
    exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ d1) (to_sub ratR ratO _ _ d1)) (by lib_ring)
  · rw [e3_l]
    generalize invQ (ratR.add ratR.one (RingDir.e3 ratR.one j)) = q at i e d2
    generalize RingDir.e3 ratR.one j = z at E e ⊢
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ E (to_sub ratR ratO _ _ d2)) (ratO.mul_nonneg _ _ hε.1 i.1)) ?_
    refine Eq.trans (b := ratR.add (ratR.mul ε (ratR.mul (ratR.add ratR.one z) q)) (ratR.neg (ratR.mul δ z))) ?_ (by lib_ring)
    rw [e]
    lib_ring

/-! ## the box -/

theorem l2_p : ∀ j, YMChain.Pos ratR ratO (l2 j)
  | 0 => HomPos.pos_ge _ (ratO.le_refl _)
  | j + 1 => HomPos.pos_mul _ _ (l2_p j) (HomPos.pos_ge _ (of_cert ratR ratO _ _ _ o1 (by lib_ring)))

theorem pot_mu (V : Nat) (u : Nat → Nat → Q) (ρ m : Nat → Q) (μ : Q)
    (P : ∀ g : Nat → Q, su V (fun y => ratR.mul (g y) (g y)) = su V (fun k => ratR.mul (ρ k) (ratR.mul (am V u k g) (am V u k g)))) (g : Nat → Q) :
    pot V u ρ (fun k => ratR.add (m k) μ) g = ratR.add (pot V u ρ m g) (ratR.mul μ (su V (fun y => ratR.mul (g y) (g y)))) := by
  rw [P g]
  unfold pot
  rw [← su_mul, ← su_add]
  refine su_ext V _ _ (fun k _ => ?_)
  show ratR.mul (ρ k) (ratR.mul (ratR.add (m k) μ) (ratR.mul (am V u k g) (am V u k g))) = ratR.add (ratR.mul (ρ k) (ratR.mul (m k) (ratR.mul (am V u k g) (am V u k g)))) (ratR.mul μ (ratR.mul (ρ k) (ratR.mul (am V u k g) (am V u k g))))
  generalize am V u k g = z
  lib_ring

/-- the form of a slice with the mass μ, in numbers -/
def Am (j : Nat) (w1 w2 w3 : Q × Q) (μ : Q) (V : Nat) (κ' : Sum (Pt (j + 1) × (Pt (j + 1) × Pt (j + 1))) (Pt (j + 1) × (Pt (j + 1) × Pt (j + 1))) → Nat) (f : Nat → Q) : Q :=
  ratR.add (Sl (j + 1) w1 w2 w3 (fun x => f (κ' x))) (ratR.mul μ (su V (fun y => ratR.mul (f y) (f y))))

set_option maxHeartbeats 4000000 in
/-- **the ratio of the two boxes** -/
theorem ratio (j p g T N : Nat) (hH : nj j 1 = (p + 1) * g) (hT : 4 * g + 4 * g ≤ T) (hN1 : N + 1 = T + T) (w1 w2 w3 : Q × Q) (h1 : PowTree.C1 w1) (h2 : PowTree.C1 w2) (h3 : PowTree.C1 w3)
    (μ c : Q) (hμ : YMChain.Pos ratR ratO μ) (c0 : ratO.le ratR.zero c) (hc : ratO.le (fo ratR) (ratR.mul c (ratR.mul (ratR.mul (SU2Char.cN ratR (T + T)) (SU2Char.cN ratR (T + T))) μ))) (V : Nat)
    (κ : Nat → Sum (Pt (j + 1) × (Pt (j + 1) × Pt (j + 1))) (Pt (j + 1) × (Pt (j + 1) × Pt (j + 1)))) (κ' : Sum (Pt (j + 1) × (Pt (j + 1) × Pt (j + 1))) (Pt (j + 1) × (Pt (j + 1) × Pt (j + 1))) → Nat)
    (hV : V = nj (j + 1) (nj (j + 1) (nj (j + 1) 1)) + nj (j + 1) (nj (j + 1) (nj (j + 1) 1)))
    (hN : Nm' (sd (sp (ps (j + 1)) (sp (ps (j + 1)) (ps (j + 1)))) (sp (ps (j + 1)) (sp (ps (j + 1)) (ps (j + 1))))) V κ κ')
    (D E : PD (V * (N + 1))) (hD : Is (V * (N + 1)) D (fun f => bx V (Am j w1 w2 w3 μ V κ') (pf V N f) N)) (hE : Is (V * (N + 1)) E (fun f => bx V (Am j w1 w2 w3 μ V κ') (af V N f) N)) :
    ratO.le (ratR.mul (ratR.mul (k1 p) (k1 p)) (pd (V * (N + 1)) E))
      (ratR.mul (ratR.mul (fo ratR) (ratR.mul (ratR.mul (k2 p) (ratR.add ratR.one c)) (ratR.mul (k2 p) (ratR.add ratR.one c)))) (pd (V * (N + 1)) D)) := by
  have t0 : ratO.le ratR.zero (tw ratR) := nn_add ratR ratO _ _ o1 o1
  have tp : 0 < T + T := by
    rw [← hN1]
    exact Nat.succ_pos N
  -- the numbers
  have iμ := SphPos.inv_pos _ hμ
  have eμ : ratR.mul μ (invQ μ) = ratR.one := mul_invQ _ hμ.2
  have ν0 : ratO.le ratR.zero (ratR.mul (tw ratR) (invQ μ)) := ratO.mul_nonneg _ _ t0 iμ.1
  have νp : YMChain.Pos ratR ratO (ratR.mul (tw ratR) (invQ μ)) := HomPos.pos_mul _ _ (HomPos.pos_ge _ (of_cert ratR ratO _ _ _ o1 (by
    unfold tw
    lib_ring))) iμ
  have C0 := Cf_nn N
  have Wp : YMChain.Pos ratR ratO (ratR.mul (ratR.add ratR.one (Cf N)) (ratR.mul (tw ratR) (invQ μ))) := HomPos.pos_mul _ _ (HomPos.pos_ge _ (of_cert ratR ratO _ _ _ C0 (by lib_ring))) νp
  have iW := SphPos.inv_pos _ Wp
  have eW : ratR.mul (ratR.mul (ratR.add ratR.one (Cf N)) (ratR.mul (tw ratR) (invQ μ))) (invQ (ratR.mul (ratR.add ratR.one (Cf N)) (ratR.mul (tw ratR) (invQ μ)))) = ratR.one := mul_invQ _ Wp.2
  obtain ⟨x1, px1, r1⟩ := root2 (V * (N + 1))
  obtain ⟨x2, px2, r2⟩ := root2 V
  obtain ⟨x, px, lx1, lx2⟩ := SphPos.qmin x1 x2 px1 px2
  obtain ⟨h, ph, qh⟩ := GoodPt.hlf μ hμ
  obtain ⟨ε', pε', e1, e2⟩ := SphPos.qmin h (ratR.mul x (invQ (ratR.mul (ratR.add ratR.one (Cf N)) (ratR.mul (tw ratR) (invQ μ))))) ph (HomPos.pos_mul _ _ px iW)
  obtain ⟨δ, pδ, δ1, hε⟩ := small ε' pε' j
  have ε0 := e3_nn δ pδ.1 j
  obtain ⟨s1, s2, s3, D1, D2, D3, TT, RR, cs⟩ := RingDir.slice_dir δ pδ δ1 j w1 w2 w3 h1 h2 h3
  generalize RingDir.e3 δ j = ε at hε ε0 cs
  have lp : YMChain.Pos ratR ratO (ratR.mul (l2 (j + 1)) (ratR.mul (l2 (j + 1)) (l2 (j + 1)))) := HomPos.pos_mul _ _ (l2_p _) (HomPos.pos_mul _ _ (l2_p _) (l2_p _))
  have A0 := NumSys.nums cs lp V κ κ' hN
  generalize ratR.mul (l2 (j + 1)) (ratR.mul (l2 (j + 1)) (l2 (j + 1))) = lam at cs lp A0
  have ip := SphPos.inv_pos _ lp
  have el : ratR.mul lam (invQ lam) = ratR.one := mul_invQ _ lp.2
  have el' : ratR.mul (invQ lam) lam = ratR.one := (ratR.mul_comm _ _).trans el
  have P := NumSys.P (sm_d cs.sm cs.sm) cs.ob V κ κ' hN (invQ lam) el'
  have Or := NumSys.Or cs.ob V κ κ' hN (invQ lam) el'
  have Co := NumSys.Co cs.ob V κ κ' hN (invQ lam) el'
  have E0 : ∀ g : Nat → Q, ratO.le ratR.zero (su V (fun y => ratR.mul (g y) (g y))) := fun g => su_nn V _ (fun y _ => TwistGap.sq0 ratR ratO _)
  have mk0 : ∀ k, ratO.le ratR.zero (mk j s1 s2 s3 κ k) := fun k => nn_add ratR ratO _ _ (TwistGap.sq0 ratR ratO _) (nn_add ratR ratO _ _ (TwistGap.sq0 ratR ratO _) (TwistGap.sq0 ratR ratO _))
  have hm : ∀ k, k < V → ratO.le ratR.zero (ratR.add (mk j s1 s2 s3 κ k) μ) := fun k _ => nn_add ratR ratO _ _ (mk0 k) hμ.1
  have pm : ∀ g, pot V (uu TT κ κ') (fun _ => invQ lam) (fun k => ratR.add (mk j s1 s2 s3 κ k) μ) g = ratR.add (pot V (uu TT κ κ') (fun _ => invQ lam) (mk j s1 s2 s3 κ) g) (ratR.mul μ (su V (fun y => ratR.mul (g y) (g y)))) :=
    pot_mu V _ (fun _ => invQ lam) (mk j s1 s2 s3 κ) μ P
  have A1 : ∀ g, ratO.le (Am j w1 w2 w3 μ V κ' g) (ratR.add (pot V (uu TT κ κ') (fun _ => invQ lam) (fun k => ratR.add (mk j s1 s2 s3 κ k) μ) g) (ratR.mul ε (su V (fun y => ratR.mul (g y) (g y))))) := fun g => by
    rw [pm g]
    exact of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ (A0 g).1) (by
      unfold Am mk
      generalize su V (fun y => ratR.mul (g y) (g y)) = n2
      lib_ring)
  have A2 : ∀ g, ratO.le (pot V (uu TT κ κ') (fun _ => invQ lam) (fun k => ratR.add (mk j s1 s2 s3 κ k) μ) g) (ratR.add (Am j w1 w2 w3 μ V κ' g) (ratR.mul ε (su V (fun y => ratR.mul (g y) (g y))))) := fun g => by
    rw [pm g]
    exact of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ (A0 g).2) (by
      unfold Am mk
      generalize su V (fun y => ratR.mul (g y) (g y)) = n2
      lib_ring)
  have p0 : ∀ g, ratO.le ratR.zero (pot V (uu TT κ κ') (fun _ => invQ lam) (mk j s1 s2 s3 κ) g) := fun g =>
    su_nn V _ (fun k _ => ratO.mul_nonneg _ _ ip.1 (ratO.mul_nonneg _ _ (mk0 k) (TwistGap.sq0 ratR ratO _)))
  -- 2 A ≥ μ |g|²
  have hA : ∀ g, ratO.le (ratR.mul μ (su V (fun y => ratR.mul (g y) (g y)))) (ratR.mul (tw ratR) (Am j w1 w2 w3 μ V κ' g)) := fun g => by
    have a := A2 g
    rw [pm g] at a
    have b := p0 g
    have d := ratO.mul_nonneg _ _ (E0 g) (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ hε) (to_sub ratR ratO _ _ e1))
    rw [← qh] at a ⊢
    generalize su V (fun y => ratR.mul (g y) (g y)) = n2 at a d ⊢
    generalize pot V (uu TT κ κ') (fun _ => invQ lam) (mk j s1 s2 s3 κ) g = y at a b
    generalize Am j w1 w2 w3 (ratR.add h h) V κ' g = z at a ⊢
    have a2 := to_sub ratR ratO _ _ a
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ a2 a2) (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ b b) (nn_add ratR ratO _ _ d d))) ?_
    unfold tw
    lib_ring
  have hν : ∀ f : Nat → Q, ratO.le (su (V * (N + 1)) (fun i => ratR.mul (f i) (f i))) (ratR.mul (ratR.mul (tw ratR) (invQ μ)) (bx V (Am j w1 w2 w3 μ V κ') (pf V N f) N)) := fun f => by
    rw [← BoxPiv.nn_pf V N f]
    unfold nn bx
    rw [← su_mul]
    refine su_le (N + 1) _ _ (fun t _ => ?_)
    have a := hA (pf V N f t)
    have b : ratO.le ratR.zero (su V (fun y => ratR.mul (ratR.add (pf V N f (t + 1) y) (ratR.neg (pf V N f t y))) (ratR.add (pf V N f (t + 1) y) (ratR.neg (pf V N f t y))))) := su_nn V _ (fun y _ => TwistGap.sq0 ratR ratO _)
    generalize su V (fun y => ratR.mul (ratR.add (pf V N f (t + 1) y) (ratR.neg (pf V N f t y))) (ratR.add (pf V N f (t + 1) y) (ratR.neg (pf V N f t y)))) = b1 at b ⊢
    generalize Am j w1 w2 w3 μ V κ' (pf V N f t) = z at a ⊢
    generalize su V (fun y => ratR.mul (pf V N f t y) (pf V N f t y)) = n2 at a ⊢
    generalize invQ μ = q at iμ eμ ν0 ⊢
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ iμ.1 (to_sub ratR ratO _ _ a)) (ratO.mul_nonneg _ _ ν0 b)) ?_
    refine Eq.trans (b := ratR.add (ratR.mul (ratR.mul (tw ratR) q) (ratR.add b1 z)) (ratR.neg (ratR.mul (ratR.mul μ q) n2))) ?_ (by lib_ring)
    rw [eμ, ratR.one_mul]
  -- the determinants
  have dp : ∀ k, YMChain.Pos ratR ratO (du (T + T) μ (mk j s1 s2 s3 κ k)) := fun k => ModeRat.du_p (T + T) tp μ hμ _ (mk0 k)
  have de : ∀ k, ratR.mul (du (T + T) μ (mk j s1 s2 s3 κ k)) (invQ (du (T + T) μ (mk j s1 s2 s3 κ k))) = ratR.one := fun k => mul_invQ _ (dp k).2
  have di : ∀ k, ratO.le ratR.zero (invQ (du (T + T) μ (mk j s1 s2 s3 κ k))) := fun k => (SphPos.inv_pos _ (dp k)).1
  -- the shifts
  obtain ⟨F, hF⟩ := BoxPiv.fin (α := (Nat → Q) × Q × Q) (fun _ => ratR.zero, ratR.zero, ratR.zero)
    (fun k y => y.1 0 = ratR.zero ∧ y.1 (N + 1) = ratR.neg (tw ratR) ∧ (∀ t, t ≤ N + 1 → RadMom.ab ratR ratO (y.1 t) (tw ratR)) ∧ ratO.le ratR.zero y.2.1 ∧ ratO.le ratR.zero y.2.2 ∧
      ratR.mul y.2.1 y.2.2 = ratR.mul (fo ratR) (invQ (du (T + T) μ (mk j s1 s2 s3 κ k))) ∧ Good y.1 y.2.1 y.2.2 (ratR.add (mk j s1 s2 s3 κ k) μ) N) V (fun k hk => by
    obtain ⟨s, w, d, a1, a2, a3, a4, a5, a6, a7⟩ := mode_b (ratR.add (mk j s1 s2 s3 κ k) μ) (hm k hk) N (invQ (du (T + T) μ (mk j s1 s2 s3 κ k))) (di k) (by
      rw [hN1]
      exact de k)
    exact ⟨(s, w, d), a1, a2, a3, a4, a5, a6, fun a ha => (a7 a ha).2⟩)
  have R := BoxPiv.ratio V N (uu TT κ κ') (fun _ => invQ lam) (fun _ => lam) (fun k => ratR.add (mk j s1 s2 s3 κ k) μ) (fun k => invQ (du (T + T) μ (mk j s1 s2 s3 κ k)))
    P Or Co (fun _ _ => ip.1) (fun _ _ => lp.1) (fun _ _ => el') hm (Am j w1 w2 w3 μ V κ') ε (ratR.mul (tw ratR) (invQ μ)) (Cf N) ε0 ν0 C0 A1 A2 hν
    (fun k => (F k).1) (fun k => (F k).2.1) (fun k => (F k).2.2) (fun k hk => (hF k hk).1) (fun k hk => (hF k hk).2.1) (fun k hk => (hF k hk).2.2.2.1) (fun k hk => (hF k hk).2.2.2.2.1)
    (fun k hk => (hF k hk).2.2.2.2.2.1) (fun k hk => (hF k hk).2.2.2.2.2.2)
    (hC V N (uu TT κ κ') (fun _ => invQ lam) P Or (fun _ _ => ip.1) (fun k => (F k).1) (fun k hk => (hF k hk).1) (fun k hk => (hF k hk).2.2.1)) D E hD hE
  have M := ModeRat.num_r j p g T hH hT s1 s2 s3 D1 D2 D3 μ c hμ c0 hc V κ κ' hV hN
  -- the powers
  have y1 : ratO.le (ratR.mul (ratR.mul ε (ratR.add ratR.one (Cf N))) (ratR.mul (tw ratR) (invQ μ))) x := by
    have a := ratO.le_trans _ _ _ hε e2
    generalize ratR.mul (tw ratR) (invQ μ) = ν at eW a Wp ⊢
    generalize invQ (ratR.mul (ratR.add ratR.one (Cf N)) ν) = q at eW a
    refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ Wp.1 (to_sub ratR ratO _ _ a)) ?_
    refine Eq.trans (b := ratR.add (ratR.mul x (ratR.mul (ratR.mul (ratR.add ratR.one (Cf N)) ν) q)) (ratR.neg (ratR.mul (ratR.mul ε (ratR.add ratR.one (Cf N))) ν))) ?_ (by lib_ring)
    rw [eW]
    lib_ring
  have y2 : ratO.le (ratR.mul ε (ratR.mul (tw ratR) (invQ μ))) x := by
    refine ratO.le_trans _ _ _ ?_ y1
    refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ ε0 C0) ν0) (by lib_ring)
  have z1 := r1 _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ ε0 (nn_add ratR ratO _ _ o1 C0)) ν0) (ratO.le_trans _ _ _ y1 lx1)
  have z2 := r2 _ (ratO.mul_nonneg _ _ ε0 ν0) (ratO.le_trans _ _ _ y2 lx2)
  generalize ratR.mul (tw ratR) (invQ μ) = ν at R z1 z2 ν0
  have f0 : ratO.le ratR.zero (fo ratR) := nn_add ratR ratO _ _ t0 t0
  have εν := ratO.mul_nonneg _ _ ε0 ν0
  -- the factors of the modes
  have u1 : ratO.le ratR.zero (PivGau.pr (fun k => ratR.add ratR.one (ratR.mul (ratR.mul (fo ratR) (invQ (du (T + T) μ (mk j s1 s2 s3 κ k)))) (ratR.add ratR.one (ratR.mul ε ν)))) V) ∧
      ratO.le (PivGau.pr (fun k => ratR.add ratR.one (ratR.mul (ratR.mul (fo ratR) (invQ (du (T + T) μ (mk j s1 s2 s3 κ k)))) (ratR.add ratR.one (ratR.mul ε ν)))) V)
        (PivGau.pr (fun k => ratR.mul (ratR.add ratR.one (ratR.mul (fo ratR) (invQ (du (T + T) μ (mk j s1 s2 s3 κ k))))) (ratR.add ratR.one (ratR.mul ε ν))) V) :=
    pr_le _ _ V (fun k _ => ⟨nn_add ratR ratO _ _ o1 (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ f0 (di k)) (nn_add ratR ratO _ _ o1 εν)), of_cert ratR ratO _ _ _ εν (by
      generalize invQ (du (T + T) μ (mk j s1 s2 s3 κ k)) = z
      lib_ring)⟩)
  have u2 : PivGau.pr (fun k => ratR.mul (ratR.add ratR.one (ratR.mul (fo ratR) (invQ (du (T + T) μ (mk j s1 s2 s3 κ k))))) (ratR.add ratR.one (ratR.mul ε ν))) V =
      ratR.mul (PivGau.pr (fun k => ratR.add ratR.one (ratR.mul (fo ratR) (invQ (du (T + T) μ (mk j s1 s2 s3 κ k))))) V) (PivGau.pc (ratR.add ratR.one (ratR.mul ε ν)) V) :=
    pr_mul (fun k => ratR.add ratR.one (ratR.mul (fo ratR) (invQ (du (T + T) μ (mk j s1 s2 s3 κ k))))) (fun _ => ratR.add ratR.one (ratR.mul ε ν)) V
  have u3 : PivGau.pr (fun k => ratR.add (du (T + T) μ (mk j s1 s2 s3 κ k)) (fo ratR)) V =
      ratR.mul (PivGau.pr (fun k => ratR.add ratR.one (ratR.mul (fo ratR) (invQ (du (T + T) μ (mk j s1 s2 s3 κ k))))) V) (PivGau.pr (fun k => du (T + T) μ (mk j s1 s2 s3 κ k)) V) := by
    rw [← pr_mul]
    refine pr_ext _ _ V (fun k _ => ?_)
    have a := de k
    generalize invQ (du (T + T) μ (mk j s1 s2 s3 κ k)) = z at a ⊢
    generalize du (T + T) μ (mk j s1 s2 s3 κ k) = y at a ⊢
    refine Eq.trans (b := ratR.add y (ratR.mul (fo ratR) (ratR.mul y z))) ?_ (by lib_ring)
    rw [a]
    lib_ring
  have u4 : ratO.le ratR.zero (PivGau.pr (fun k => ratR.add ratR.one (ratR.mul (fo ratR) (invQ (du (T + T) μ (mk j s1 s2 s3 κ k))))) V) :=
    (pr_le _ _ V (fun k _ => ⟨nn_add ratR ratO _ _ o1 (ratO.mul_nonneg _ _ f0 (di k)), ratO.le_refl _⟩)).1
  have u5 := pr_pos (fun k => du (T + T) μ (mk j s1 s2 s3 κ k)) V (fun k _ => dp k)
  have u6 : ratO.le ratR.zero (PivGau.pc (ratR.add ratR.one (ratR.mul (ratR.mul ε (ratR.add ratR.one (Cf N))) ν)) (V * (N + 1))) :=
    (pr_le (fun _ => ratR.add ratR.one (ratR.mul (ratR.mul ε (ratR.add ratR.one (Cf N))) ν)) _ (V * (N + 1)) (fun _ _ => ⟨nn_add ratR ratO _ _ o1 (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ ε0 (nn_add ratR ratO _ _ o1 C0)) ν0), ratO.le_refl _⟩)).1
  rw [u2] at u1
  rw [u3] at M
  have w0 := PivAdd.pd_nn _ D hD.1
  have K0 := ratO.mul_nonneg _ _ (ModeRat.k1_nn p) (ModeRat.k1_nn p)
  generalize PivGau.pr (fun k => ratR.add ratR.one (ratR.mul (ratR.mul (fo ratR) (invQ (du (T + T) μ (mk j s1 s2 s3 κ k)))) (ratR.add ratR.one (ratR.mul ε ν)))) V = a1 at R u1
  generalize PivGau.pr (fun k => ratR.add ratR.one (ratR.mul (fo ratR) (invQ (du (T + T) μ (mk j s1 s2 s3 κ k))))) V = a2 at u1 u4 M
  generalize PivGau.pr (fun k => du (T + T) μ (mk j s1 s2 s3 κ k)) V = a3 at u5 M
  generalize PivGau.pc (ratR.add ratR.one (ratR.mul (ratR.mul ε (ratR.add ratR.one (Cf N))) ν)) (V * (N + 1)) = b1 at R z1 u6
  generalize PivGau.pc (ratR.add ratR.one (ratR.mul ε ν)) V = b2 at u1 z2
  generalize pd (V * (N + 1)) D = d1 at R w0 ⊢
  generalize pd (V * (N + 1)) E = d2 at R ⊢
  generalize ratR.mul (k1 p) (k1 p) = K1 at M K0 ⊢
  generalize ratR.mul (ratR.mul (k2 p) (ratR.add ratR.one c)) (ratR.mul (k2 p) (ratR.add ratR.one c)) = K2 at M ⊢
  -- K1 a2 ≤ K2
  have m1 : ratO.le (ratR.mul K1 a2) K2 := by
    have i := SphPos.inv_pos _ u5
    have ei : ratR.mul a3 (invQ a3) = ratR.one := mul_invQ _ u5.2
    generalize invQ a3 = q at i ei
    refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ i.1 (to_sub ratR ratO _ _ M)) ?_
    refine Eq.trans (b := ratR.mul (ratR.mul a3 q) (ratR.add K2 (ratR.neg (ratR.mul K1 a2)))) ?_ (by lib_ring)
    rw [ei, ratR.one_mul]
  -- a1 b1 ≤ 4 a2
  have m2 : ratO.le (ratR.mul a1 b1) (ratR.mul (fo ratR) a2) := by
    have a := ratO.mul_nonneg _ _ u4 (to_sub ratR ratO _ _ z2)
    have b := ratO.mul_nonneg _ _ u6 (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ u1.2) a)
    have d := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ t0 u4) (to_sub ratR ratO _ _ z1)
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ b d) ?_
    unfold fo tw
    lib_ring
  have n1 := ratO.mul_nonneg _ _ K0 (to_sub ratR ratO _ _ R)
  have n2 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ K0 w0) (to_sub ratR ratO _ _ m2)
  have n3 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ f0 w0) (to_sub ratR ratO _ _ m1)
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ n1 (nn_add ratR ratO _ _ n2 n3)) ?_
  lib_ring

end ScalRat
#print axioms ScalRat.vv_mo
#print axioms ScalRat.mode_b
#print axioms ScalRat.pr_le
#print axioms ScalRat.pr_ext
#print axioms ScalRat.pr_mul
#print axioms ScalRat.pr_pos
#print axioms ScalRat.cc_nn
#print axioms ScalRat.pc_le
#print axioms ScalRat.root2
#print axioms ScalRat.su_c
#print axioms ScalRat.Cf_nn
#print axioms ScalRat.hC
#print axioms ScalRat.er_l
#print axioms ScalRat.er_nn
#print axioms ScalRat.e3_nn
#print axioms ScalRat.e3_l
#print axioms ScalRat.small
#print axioms ScalRat.l2_p
#print axioms ScalRat.pot_mu
#print axioms ScalRat.ratio
