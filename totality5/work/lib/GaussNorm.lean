/-
  lib/GaussNorm.lean — T46 shared library, cycle 345 (G20): norm of the Gauss sum.

  The GaussJacobi setting plus χ̄ (χ(x)χ̄(x) = 1, x ≠ 0), Σ χ̄ = 0, ψ(0) = 1, ψ nontrivial (c ≠ 0 ⇒ Σ_x ψ(cx) = 0):
    gauss_norm    G(χ)G(χ̄) = χ(−1)·q            (q = Σ_x 1)
  (With y = xu, Σ_x Σ_u χ̄(u)ψ(x(1+u)); swapping the sums leaves only u = −1.)
  Lean 4 core only, no axioms.
-/
import lib.GaussJacobi

namespace LibGaussNorm
open DetChain LibRing LibSum LibSemi LibLegSum LibPoly LibGaussJacobi

variable {R : Type} [DecidableEq R] (K : CRing R) {E : Type} (KE : CRing E)
  (els : List R) (hd : Dist els) (hall : ∀ x, x ∈ els) (χ χb ψ : R → E)

include hd hall in
/-- **G(χ)G(χ̄) = χ(−1)·q.** -/
theorem gauss_norm (hχ : ∀ x y, χ (K.mul x y) = KE.mul (χ x) (χ y)) (hb : ∀ x y, χb (K.mul x y) = KE.mul (χb x) (χb y))
    (hχ0 : χ K.zero = KE.zero) (hinvχ : ∀ x, x ≠ K.zero → KE.mul (χ x) (χb x) = KE.one)
    (hsb : sum (toSemi KE) χb els = KE.zero)
    (hψ : ∀ x y, ψ (K.add x y) = KE.mul (ψ x) (ψ y)) (hψ0 : ψ K.zero = KE.one)
    (hnt : ∀ c, c ≠ K.zero → sum (toSemi KE) (fun x => ψ (K.mul c x)) els = KE.zero)
    (hinv : ∀ t, t ≠ K.zero → ∃ ti, K.mul t ti = K.one) (h10 : K.one ≠ K.zero) :
    KE.mul (G KE els ψ χ) (G KE els ψ χb) = KE.mul (χ (K.neg K.one)) (sum (toSemi KE) (fun _ => KE.one) els) := by
  unfold G
  -- outer x, inner u
  have e1 : KE.mul (sum (toSemi KE) (fun x => KE.mul (χ x) (ψ x)) els) (sum (toSemi KE) (fun y => KE.mul (χb y) (ψ y)) els)
      = sum (toSemi KE) (fun x => sum (toSemi KE) (fun u => KE.mul (χb u) (ψ (K.mul x (K.add K.one u)))) els) els := by
    refine Eq.trans (sum_mul (toSemi KE) _ _ els) ?_
    apply sum_ext (toSemi KE); intro x
    refine Eq.trans (mul_sum (toSemi KE) _ _ els) ?_
    by_cases hx : x = K.zero
    · rw [hx, hχ0]
      have l1 : sum (toSemi KE) (fun a => (toSemi KE).mul (KE.mul KE.zero (ψ K.zero)) (KE.mul (χb a) (ψ a))) els = KE.zero := by
        refine Eq.trans (mul_sum (toSemi KE) _ _ els).symm ?_; show KE.mul (KE.mul KE.zero _) _ = KE.zero; lib_ring
      have l2 : sum (toSemi KE) (fun u => KE.mul (χb u) (ψ (K.mul K.zero (K.add K.one u)))) els = KE.zero := by
        rw [sum_ext (toSemi KE) _ (fun u => KE.mul (χb u) (ψ K.zero)) (fun u => by rw [show K.mul K.zero (K.add K.one u) = K.zero by lib_ring])]
        refine Eq.trans (sum_mul (toSemi KE) _ _ els).symm ?_; rw [hsb]; show KE.mul KE.zero _ = KE.zero; lib_ring
      rw [l1, l2]
    · obtain ⟨xi, hxi⟩ := hinv x hx
      have e := reindex_bij (toSemi KE) els (oh KE els hd hall) (fun u => K.mul x u) (fun y => K.mul xi y)
        (fun y => by show K.mul x (K.mul xi y) = y; rw [← K.mul_assoc, hxi]; lib_ring)
        (fun y => by show K.mul xi (K.mul x y) = y; rw [← K.mul_assoc, K.mul_comm xi x, hxi]; lib_ring)
        (fun y => KE.mul (KE.mul (χ x) (ψ x)) (KE.mul (χb y) (ψ y)))
      refine Eq.trans e.symm ?_
      apply sum_ext (toSemi KE); intro u
      show KE.mul (KE.mul (χ x) (ψ x)) (KE.mul (χb (K.mul x u)) (ψ (K.mul x u))) = KE.mul (χb u) (ψ (K.mul x (K.add K.one u)))
      rw [hb, show K.mul x (K.add K.one u) = K.add x (K.mul x u) by lib_ring, hψ]
      have := hinvχ x hx
      calc KE.mul (KE.mul (χ x) (ψ x)) (KE.mul (KE.mul (χb x) (χb u)) (ψ (K.mul x u)))
          = KE.mul (KE.mul (χ x) (χb x)) (KE.mul (χb u) (KE.mul (ψ x) (ψ (K.mul x u)))) := by lib_ring
        _ = _ := by rw [this]; lib_ring
  rw [e1, sum_swap (toSemi KE)]
  -- inner: 0 if u ≠ −1, q if u = −1
  have pt : ∀ u, sum (toSemi KE) (fun x => KE.mul (χb u) (ψ (K.mul x (K.add K.one u)))) els
      = KE.mul (indK (toSemi KE) (decide (u = K.neg K.one))) (KE.mul (χb u) (sum (toSemi KE) (fun _ => KE.one) els)) := by
    intro u
    refine Eq.trans (mul_sum (toSemi KE) _ _ els).symm ?_
    by_cases hu : u = K.neg K.one
    · rw [decide_eq_true hu]
      rw [sum_ext (toSemi KE) _ (fun _ => KE.one) (fun x => by rw [hu, show K.mul x (K.add K.one (K.neg K.one)) = K.zero by lib_ring, hψ0])]
      show KE.mul (χb u) _ = KE.mul KE.one _; lib_ring
    · rw [decide_eq_false hu]
      have hc : K.add K.one u ≠ K.zero := fun e => hu (calc
        u = K.add (K.add K.one u) (K.neg K.one) := by lib_ring
        _ = K.add K.zero (K.neg K.one) := by rw [e]
        _ = K.neg K.one := by lib_ring)
      rw [sum_ext (toSemi KE) _ (fun x => ψ (K.mul (K.add K.one u) x)) (fun x => by rw [K.mul_comm]), hnt _ hc]
      show KE.mul (χb u) KE.zero = KE.mul KE.zero _; lib_ring
  rw [sum_ext (toSemi KE) _ _ pt]
  refine Eq.trans (pickK (toSemi KE) els (K.neg K.one) (oh KE els hd hall _)
    (fun u => KE.mul (χb u) (sum (toSemi KE) (fun _ => KE.one) els))) ?_
  -- χ̄(−1) = χ(−1)
  have h1 : χ K.one = KE.one := by
    have a := hinvχ K.one h10
    have b : χ K.one = KE.mul (χ K.one) (χ K.one) := by rw [← hχ]; rw [show K.mul K.one K.one = K.one by lib_ring]
    calc χ K.one = KE.mul (χ K.one) (KE.mul (χ K.one) (χb K.one)) := by rw [a]; lib_ring
      _ = KE.mul (KE.mul (χ K.one) (χ K.one)) (χb K.one) := by lib_ring
      _ = KE.mul (χ K.one) (χb K.one) := by rw [← b]
      _ = KE.one := a
  have hn1 : K.neg K.one ≠ K.zero := fun e => h10 (by rw [show K.one = K.neg (K.neg K.one) by lib_ring, e]; lib_ring)
  have h2 : KE.mul (χ (K.neg K.one)) (χ (K.neg K.one)) = KE.one := by
    rw [← hχ, show K.mul (K.neg K.one) (K.neg K.one) = K.one by lib_ring, h1]
  have h3 : χb (K.neg K.one) = χ (K.neg K.one) := by
    calc χb (K.neg K.one) = KE.mul (KE.mul (χ (K.neg K.one)) (χ (K.neg K.one))) (χb (K.neg K.one)) := by rw [h2]; lib_ring
      _ = KE.mul (χ (K.neg K.one)) (KE.mul (χ (K.neg K.one)) (χb (K.neg K.one))) := by lib_ring
      _ = χ (K.neg K.one) := by rw [hinvχ _ hn1]; lib_ring
  show KE.mul (χb (K.neg K.one)) _ = _
  rw [h3]

end LibGaussNorm

#print axioms LibGaussNorm.gauss_norm
