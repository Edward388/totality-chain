/-
  lib/QuadSum.lean — T46 shared library, cycle 37: Legendre sums of quadratics.

  p = 2m + 3 prime, h = 2⁻¹, discriminant Δ' = (b h)² − c:
    quad_sum         Δ' ≠ 0 ⇒ Σ_x ((x² + b x + c)/p) = −1
    quad_sum_deg     Δ' = 0 ⇒ Σ_x ((x² + b x + c)/p) = p − 1
    pair_sum         a ≠ 0 ⇒ Σ_x ((x (x + a))/p) = −1          (the leg_pair form of BSD)
  Proof: reindex by x ↦ x − b h (lib/LegSum.reindex_bij), (x − bh)² + b(x − bh) + c = x² − Δ' (2h = 1, lib_lc),
  then Jacobsthal from cycle 34. The degenerate case is Σ_y (y²/p) = #{y ≠ 0}.

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Jacobsthal

namespace LibQuadSum
open DetChain LibRing LibSum LibSemi LibMod LibZp LibEulerCrit LibLeg LibLegSum LibSqrt LibJac

variable (m : Nat) (hp : Prime1 (k m))
include hp

omit hp in
/-- Reindexing: Σ_x f x = Σ_y f (y − t). -/
theorem shift_sum (t : ZN (k m)) (f : ZN (k m) → Int) :
    sum ZK f (allZN m) = sum ZK (fun y => f (sub (znR (k m)) y t)) (allZN m) := by
  let F := znR (k m)
  exact (reindex_bij ZK (allZN m) (onehot_allZN m ZK) (fun y => sub F y t) (fun x => F.add x t)
    (fun x => by show sub F (F.add x t) t = x; lib_ring) (fun y => by show F.add (sub F y t) t = y; lib_ring) f).symm

omit hp in
/-- Completing the square: (y − bh)² + b(y − bh) + c = y² − ((bh)² − c). -/
theorem complete_sq (h b c y : ZN (k m)) (hh : (znR (k m)).mul ((znR (k m)).add (znR (k m)).one (znR (k m)).one) h = (znR (k m)).one) :
    let F := znR (k m)
    F.add (F.add (F.mul (sub F y (F.mul b h)) (sub F y (F.mul b h))) (F.mul b (sub F y (F.mul b h)))) c
      = sub F (F.mul y y) (sub F (F.mul (F.mul b h) (F.mul b h)) c) := by
  intro F
  lib_lc F [hh] [sub F (F.mul (F.mul b b) h) (F.mul b y)]

/-- **Sum of a quadratic.** Δ' = (bh)² − c ≠ 0 ⇒ Σ_x ((x² + bx + c)/p) = −1. -/
theorem quad_sum (b c h : ZN (k m)) (hh : (znR (k m)).mul ((znR (k m)).add (znR (k m)).one (znR (k m)).one) h = (znR (k m)).one)
    (hΔ : sub (znR (k m)) ((znR (k m)).mul ((znR (k m)).mul b h) ((znR (k m)).mul b h)) c ≠ (znR (k m)).zero) :
    sum ZK (fun x => leg m ((znR (k m)).add ((znR (k m)).add ((znR (k m)).mul x x) ((znR (k m)).mul b x)) c)) (allZN m) = -1 := by
  let F := znR (k m)
  rw [shift_sum m (F.mul b h)]
  rw [sum_ext ZK _ _ (fun y => congrArg (leg m) (complete_sq m h b c y hh))]
  exact jacobsthal m hp _ hΔ

/-- Degenerate: Δ' = 0 ⇒ Σ_x ((x² + bx + c)/p) = p − 1. -/
theorem quad_sum_deg (b c h : ZN (k m)) (hh : (znR (k m)).mul ((znR (k m)).add (znR (k m)).one (znR (k m)).one) h = (znR (k m)).one)
    (hΔ : sub (znR (k m)) ((znR (k m)).mul ((znR (k m)).mul b h) ((znR (k m)).mul b h)) c = (znR (k m)).zero) :
    sum ZK (fun x => leg m ((znR (k m)).add ((znR (k m)).add ((znR (k m)).mul x x) ((znR (k m)).mul b x)) c)) (allZN m)
      = Int.ofNat (k m) := by
  let F := znR (k m)
  rw [shift_sum m (F.mul b h)]
  rw [sum_ext ZK _ _ (fun y => congrArg (leg m) (complete_sq m h b c y hh))]
  rw [hΔ]
  have e : ∀ y, leg m (sub F (F.mul y y) F.zero) = ZK.add 1 (ZK.mul (-1) (indK ZK (decide (y = F.zero)))) := by
    intro y
    rw [show sub F (F.mul y y) F.zero = F.mul y y by lib_ring]
    by_cases hy : y = F.zero
    · rw [hy, decide_eq_true rfl, show F.mul F.zero F.zero = F.zero by lib_ring, leg_zero]; rfl
    · rw [decide_eq_false hy, leg_sq m hp y hy]; rfl
  rw [sum_ext ZK _ _ e, sum_add, ← mul_sum, cnt_eq]
  have h1 : sum ZK (fun _ => (1 : Int)) (allZN m) = Int.ofNat (allZN m).length := by
    generalize allZN m = l
    induction l with
    | nil => rfl
    | cons a l ih =>
      show (1 : Int) + sum ZK (fun _ => (1 : Int)) l = Int.ofNat (l.length + 1)
      rw [ih]; show (1 : Int) + Int.ofNat l.length = Int.ofNat l.length + 1; lib_int
  rw [h1, len_allZN m]
  show Int.ofNat (k m) + 1 + -1 * 1 = Int.ofNat (k m)
  lib_int

/-- **Pair sum.** a ≠ 0 ⇒ Σ_x ((x (x + a))/p) = −1. -/
theorem pair_sum (a : ZN (k m)) (ha : a ≠ (znR (k m)).zero) :
    sum ZK (fun x => leg m ((znR (k m)).mul x ((znR (k m)).add x a))) (allZN m) = -1 := by
  let F := znR (k m)
  obtain ⟨h, hh⟩ := zp_inv (k m) hp (F.add F.one F.one) (two_ne m)
  have h0 : h ≠ F.zero := by
    intro e; rw [e] at hh
    have : F.one = F.zero := by rw [← hh]; lib_ring
    exact LibLeg.neg_one_ne m (by rw [this]; lib_ring)
  have hΔ : sub F (F.mul (F.mul a h) (F.mul a h)) F.zero ≠ F.zero := by
    rw [show sub F (F.mul (F.mul a h) (F.mul a h)) F.zero = F.mul (F.mul a h) (F.mul a h) by lib_ring]
    intro e
    cases zp_noZD (k m) hp _ _ e with
    | inl e1 | inr e1 =>
      cases zp_noZD (k m) hp _ _ e1 with
      | inl e2 => exact ha e2
      | inr e2 => exact h0 e2
  rw [sum_ext ZK _ _ (fun x => congrArg (leg m)
    (show F.mul x (F.add x a) = F.add (F.add (F.mul x x) (F.mul a x)) F.zero by lib_ring))]
  exact quad_sum m hp a F.zero h hh hΔ

end LibQuadSum

#print axioms LibQuadSum.shift_sum
#print axioms LibQuadSum.complete_sq
#print axioms LibQuadSum.quad_sum
#print axioms LibQuadSum.quad_sum_deg
#print axioms LibQuadSum.pair_sum

