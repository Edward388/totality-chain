/-
  lib/Oct256A.lean — T46 shared library: character sums for the genus-2 curve v² = w⁵ + w over 𝔽_p (p = 2m+3), part A.

    stepA   Σ_a (a⁵ + a / p) = Σ_a Σ_b [ab = 1]·(a/p)·((a² + b²)/p)
    stepC   for h = 2⁻¹ and every u:  Σ_y [y² = u² − 4]·(h(u + y) / p) = ((u + 2)/p) + ((u − 2)/p)
  (Toward agent1 OPEN 256a-split: Σ_w χ(w⁵ + w) = Σ_x χ(x³ + 4x² + 2x) + Σ_x χ(x³ − 4x² + 2x).)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Jacobsthal

namespace LibOct256A
open DetChain LibRing LibSum LibSemi LibMod LibZp LibEulerCrit LibLeg LibLegSum LibSqrt

variable (m : Nat) (hp : Prime1 (k m))
include hp

theorem sq_zero (y : ZN (k m)) (h : (znR (k m)).mul y y = (znR (k m)).zero) : y = (znR (k m)).zero := by
  by_cases hy : y = (znR (k m)).zero
  · exact hy
  · obtain ⟨yi, hyi⟩ := zp_inv (k m) hp y hy
    have : y = (znR (k m)).mul (znR (k m)).zero yi := by
      rw [← h]; lib_lc (znR (k m)) [hyi] [(znR (k m)).neg y]
    rw [this]; lib_ring

omit hp in
theorem leg_eq_of_prod (a b : ZN (k m)) (h : leg m a * leg m b = 1) : leg m a = leg m b := by
  rcases leg_cases m a with ha | ha | ha <;> rcases leg_cases m b with hb | hb | hb <;> rw [ha, hb] at h ⊢ <;>
    first | rfl | exact absurd h (by decide)

/-- **Step A.** -/
theorem stepA :
    sum ZK (fun a => leg m ((znR (k m)).add ((znR (k m)).mul a ((znR (k m)).mul ((znR (k m)).mul a a) ((znR (k m)).mul a a))) a)) (allZN m)
    = sum ZK (fun a => sum ZK (fun b => ZK.mul (indK ZK (decide ((znR (k m)).mul a b = (znR (k m)).one)))
        (leg m a * leg m ((znR (k m)).add ((znR (k m)).mul a a) ((znR (k m)).mul b b)))) (allZN m)) (allZN m) := by
  let F := znR (k m)
  apply sum_ext ZK
  intro a
  by_cases ha : a = F.zero
  · have e : F.add (F.mul a (F.mul (F.mul a a) (F.mul a a))) a = F.zero := by rw [ha]; lib_ring
    rw [e, leg_zero]
    have : ∀ b, ZK.mul (indK ZK (decide (F.mul a b = F.one))) (leg m a * leg m (F.add (F.mul a a) (F.mul b b))) = ZK.zero := by
      intro b; rw [ha, leg_zero]; show _ * (0 * _) = (0 : Int); lib_int
    exact (sum_ext ZK _ _ this _).trans (sum_zero ZK _) |>.symm
  · obtain ⟨ai, hai⟩ := zp_inv (k m) hp a ha
    have hb : ∀ b, ZK.mul (indK ZK (decide (F.mul a b = F.one))) (leg m a * leg m (F.add (F.mul a a) (F.mul b b)))
        = ZK.mul (indK ZK (decide (b = ai))) (leg m a * leg m (F.add (F.mul a a) (F.mul b b))) := by
      intro b
      rw [LibGS.decide_congr (p := F.mul a b = F.one) (q := b = ai)
        (fun h => by lib_lc F [h, hai] [ai, F.neg b]) (fun h => by rw [h]; exact hai)]
    rw [sum_ext ZK _ _ hb, pickK ZK (allZN m) ai (onehot_allZN m ZK ai) (fun b => leg m a * leg m (F.add (F.mul a a) (F.mul b b)))]
    have e : F.add (F.mul a (F.mul (F.mul a a) (F.mul a a))) a = F.mul a (F.mul (F.mul a a) (F.add (F.mul a a) (F.mul ai ai))) := by
      lib_lc F [hai] [F.mul (F.add (F.mul a ai) F.one) (F.neg a)]
    show leg m (F.add (F.mul a (F.mul (F.mul a a) (F.mul a a))) a) = _
    rw [e, leg_mul m hp, leg_mul m hp, leg_sq m hp a ha]
    show leg m a * (1 * _) = _; lib_int

/-- **Step C.** With h = 2⁻¹: Σ_y [y² = u² − 4]·(h(u + y)/p) = ((u + 2)/p) + ((u − 2)/p). -/
theorem stepC (h : ZN (k m)) (hh : (znR (k m)).mul ((znR (k m)).add (znR (k m)).one (znR (k m)).one) h = (znR (k m)).one)
    (u : ZN (k m)) :
    sum ZK (fun y => ZK.mul (indK ZK (decide ((znR (k m)).mul y y
        = sub (znR (k m)) ((znR (k m)).mul u u) ((znR (k m)).add ((znR (k m)).add (znR (k m)).one (znR (k m)).one) ((znR (k m)).add (znR (k m)).one (znR (k m)).one)))))
      (leg m ((znR (k m)).mul h ((znR (k m)).add u y)))) (allZN m)
    = leg m ((znR (k m)).add u ((znR (k m)).add (znR (k m)).one (znR (k m)).one))
      + leg m (sub (znR (k m)) u ((znR (k m)).add (znR (k m)).one (znR (k m)).one)) := by
  let F := znR (k m)
  let two := F.add F.one F.one
  let c := sub F (F.mul u u) (F.add two two)
  show sum ZK (fun y => ZK.mul (indK ZK (decide (F.mul y y = c))) (leg m (F.mul h (F.add u y)))) (allZN m)
    = leg m (F.add u two) + leg m (sub F u two)
  by_cases hu : F.add u two = F.zero
  · -- u = −2: the only y is 0
    have hc : c = F.zero := by show sub F (F.mul u u) (F.add two two) = F.zero; lib_lc F [hu] [sub F u two]
    have hy : ∀ y, ZK.mul (indK ZK (decide (F.mul y y = c))) (leg m (F.mul h (F.add u y)))
        = ZK.mul (indK ZK (decide (y = F.zero))) (leg m (F.mul h (F.add u y))) := by
      intro y
      rw [LibGS.decide_congr (p := F.mul y y = c) (q := y = F.zero)
        (fun e => sq_zero m hp y (e.trans hc)) (fun e => by rw [e, hc]; lib_ring)]
    rw [sum_ext ZK _ _ hy, pickK ZK (allZN m) F.zero (onehot_allZN m ZK F.zero) (fun y => leg m (F.mul h (F.add u y)))]
    have e1 : F.mul h (F.add u F.zero) = F.neg F.one := by lib_lc F [hu, hh] [h, F.neg F.one]
    have e2 : sub F u two = F.mul (F.neg F.one) (F.mul two two) := by lib_lc F [hu] [F.one]
    have h2 : two ≠ F.zero := two_ne m
    rw [e1, hu, leg_zero, e2, leg_mul m hp, leg_sq m hp two h2]
    show _ = 0 + _ * 1; lib_int
  · have hy : ∀ y, ZK.mul (indK ZK (decide (F.mul y y = c))) (leg m (F.mul h (F.add u y)))
        = ZK.mul (indK ZK (decide (F.mul y y = c))) (leg m (F.add u two)) := by
      intro y
      cases hd : decide (F.mul y y = c) with
      | false => show ZK.mul ZK.zero _ = ZK.mul ZK.zero _; show (0 : Int) * _ = 0 * _; lib_int
      | true =>
        have hyc : F.mul y y = c := of_decide_eq_true hd
        let w := F.mul h (F.add u y)
        have hw : F.mul (F.add w F.one) (F.add w F.one) = F.mul w (F.add u two) := by
          show F.mul (F.add (F.mul h (F.add u y)) F.one) (F.add (F.mul h (F.add u y)) F.one)
            = F.mul (F.mul h (F.add u y)) (F.add u two)
          lib_lc F [hyc, hh] [F.mul h h, F.add (F.mul h (F.mul u (F.add u y))) (F.neg (F.add (F.add h h) F.one))]
        have hw1 : F.add w F.one ≠ F.zero := by
          intro e
          apply hu
          have e' : F.mul w (F.add u two) = F.zero := by rw [← hw, e]; lib_ring
          lib_lc F [e', e] [F.neg F.one, F.add u two]
        have hl : leg m w * leg m (F.add u two) = 1 := by
          rw [← leg_mul m hp, ← hw, leg_sq m hp _ hw1]
        show ZK.mul _ (leg m w) = _
        rw [leg_eq_of_prod m w _ hl]
    rw [sum_ext ZK _ _ hy, ← sum_mul ZK, sqrt_count m hp c]
    have hc : c = F.mul (F.add u two) (sub F u two) := by show sub F (F.mul u u) (F.add two two) = _; lib_ring
    have hsq : leg m (F.add u two) * leg m (F.add u two) = 1 := by rw [← leg_mul m hp, leg_sq m hp _ hu]
    rw [hc, leg_mul m hp]
    show (1 + leg m (F.add u two) * leg m (sub F u two)) * leg m (F.add u two) = _
    generalize leg m (F.add u two) = A at hsq ⊢
    generalize leg m (sub F u two) = B
    calc (1 + A * B) * A = A + B * (A * A) := by lib_int
      _ = A + B := by rw [hsq]; lib_int

end LibOct256A

#print axioms LibOct256A.stepA
#print axioms LibOct256A.stepC

#print axioms LibOct256A.sq_zero
#print axioms LibOct256A.leg_eq_of_prod
