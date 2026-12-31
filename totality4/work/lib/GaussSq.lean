/-
  lib/GaussSq.lean — T46 shared library, cycle 53: square of the Gauss element in the group ring ℤ[ℤ/p].

  LANGLANDS_LOG: "Jacobi sums … needs the Gauss-sum machinery". In the group ring, without p-th roots of unity:
  convolution of functions f, g : 𝔽_p → ℤ, (f ∗ g)(c) = Σ_a f(a) g(c − a); Gauss element G(c) = (c/p).
    leg_sq_one       c ≠ 0 ⇒ (c/p)² = 1
    conv_def         convolution
    gauss_sq_zero    (G ∗ G)(0) = (−1/p)(p − 1)
    gauss_sq_ne      c ≠ 0 ⇒ (G ∗ G)(c) = −(−1/p)
    gauss_sq         G ∗ G = (−1/p) (p·δ₀ − 1)          (all c)
  Mapping to ℤ[ζ_p] sends Σ_a e_a ↦ 0, so g² = (−1/p) p — the key identity of the Gauss-sum proof of quadratic reciprocity.

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.LegJacobi
import lib.CharSum

namespace LibGaussSq
open DetChain LibRing LibSum LibMod LibZp LibEulerCrit LibLeg LibLegSum LibSqrt LibQuadSum LibLegJac LibChar

variable (m : Nat) (hp : Prime1 (k m))

/-- Convolution (f ∗ g)(c) = Σ_a f(a) g(c − a). -/
def conv (f g : ZN (k m) → Int) (c : ZN (k m)) : Int :=
  sum ZK (fun a => f a * g (sub (znR (k m)) c a)) (allZN m)

include hp

theorem leg_sq_one (c : ZN (k m)) (hc : c ≠ (znR (k m)).zero) : leg m c * leg m c = 1 := by
  rw [← leg_mul m hp, leg_sq m hp c hc]

/-- (G ∗ G)(0) = (−1/p)(p − 1). -/
theorem gauss_sq_zero : conv m (leg m) (leg m) (znR (k m)).zero
    = leg m ((znR (k m)).neg (znR (k m)).one) * Int.ofNat (k m) := by
  let F := znR (k m)
  -- (a/p)((−a)/p) = (−1/p)(a²/p)
  have e : ∀ a, leg m a * leg m (sub F F.zero a) = leg m (F.neg F.one) * leg m (F.add (F.add (F.mul a a) (F.mul F.zero a)) F.zero) := by
    intro a
    rw [← leg_mul m hp, ← leg_mul m hp]
    congr 1; lib_ring
  unfold conv
  rw [sum_ext ZK _ _ e]
  show sum ZK (fun a => ZK.mul (leg m (F.neg F.one)) (leg m (F.add (F.add (F.mul a a) (F.mul F.zero a)) F.zero))) (allZN m) = _
  rw [← mul_sum]
  obtain ⟨h, hh⟩ := zp_inv (k m) hp (F.add F.one F.one) (two_ne m)
  rw [quad_sum_deg m hp F.zero F.zero h hh (by lib_ring)]
  rfl

/-- c ≠ 0 ⇒ (G ∗ G)(c) = −(−1/p). -/
theorem gauss_sq_ne (c : ZN (k m)) (hc : c ≠ (znR (k m)).zero) :
    conv m (leg m) (leg m) c = - leg m ((znR (k m)).neg (znR (k m)).one) := by
  let F := znR (k m)
  unfold conv
  -- reindex by a = c t
  rw [← char_sum_unit m hp LibInt.intR c hc (fun a => leg m a * leg m (sub F c a))]
  have e : ∀ t, leg m (F.mul c t) * leg m (sub F c (F.mul c t)) = leg m t * leg m (sub F F.one t) := by
    intro t
    rw [show sub F c (F.mul c t) = F.mul c (sub F F.one t) by lib_ring, leg_mul m hp, leg_mul m hp]
    have := leg_sq_one m hp c hc
    calc leg m c * leg m t * (leg m c * leg m (sub F F.one t))
        = (leg m c * leg m c) * (leg m t * leg m (sub F F.one t)) := by lib_int
      _ = leg m t * leg m (sub F F.one t) := by rw [this]; lib_int
  rw [sum_ext ZK _ _ e]
  exact jacobi_leg m hp

/-- **Square of the Gauss element.** (G ∗ G)(c) = (−1/p)·(p·[c = 0] − 1). -/
theorem gauss_sq (c : ZN (k m)) :
    conv m (leg m) (leg m) c
      = leg m ((znR (k m)).neg (znR (k m)).one) * (Int.ofNat (k m + 1) * indK ZK (decide (c = (znR (k m)).zero)) - 1) := by
  by_cases hc : c = (znR (k m)).zero
  · rw [hc, gauss_sq_zero m hp, decide_eq_true rfl]
    show _ = leg m ((znR (k m)).neg (znR (k m)).one) * (Int.ofNat (k m + 1) * 1 - 1)
    show _ = leg m ((znR (k m)).neg (znR (k m)).one) * ((Int.ofNat (k m) + 1) * 1 - 1)
    lib_int
  · rw [gauss_sq_ne m hp c hc, decide_eq_false hc]
    show _ = leg m ((znR (k m)).neg (znR (k m)).one) * (Int.ofNat (k m + 1) * 0 - 1)
    lib_int

end LibGaussSq

#print axioms LibGaussSq.gauss_sq_zero
#print axioms LibGaussSq.gauss_sq_ne
#print axioms LibGaussSq.gauss_sq

#print axioms LibGaussSq.leg_sq_one
