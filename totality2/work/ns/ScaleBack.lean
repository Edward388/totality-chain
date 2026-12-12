/-
  ns/ScaleBack.lean — T37 goal NS-CN1c-6 (undoing the step size): from |λ x| ≤ L with λ > 0 (ns/AcuteFix.all_free
  gives this for x = P_i(s)) we get |x| ≤ L/λ.
    nn_inv'      the inverse of a nonnegative rational is nonnegative
    scale_back   L − λx ≥ 0 ⇒ L λ⁻¹ − x ≥ 0
    scale_abs    both signs
  Lean 4 core plus lib/RatField. Proofs by hand.
-/
import lib.RatField

namespace ScaleBack
open LibRat LibRing

theorem nn_inv' (x : Q) (h : ratPos.nn x) : ratPos.nn (invQ x) := by
  match x, h with
  | ⟨.ofNat 0, _, _, _⟩, _ => exact ⟨0, rfl⟩
  | ⟨.ofNat (a + 1), d, _, _⟩, _ => exact nn_normQ (Nat.succ_le_succ (Nat.zero_le a)) ⟨d, rfl⟩
  | ⟨.negSucc _, _, _, _⟩, ⟨_, hk⟩ => exact Int.noConfusion hk

/-- **Dividing a bound by the step size.** -/
theorem scale_back (L lam x : Q) (hl : ratPos.nn lam) (hl0 : lam ≠ zeroQ)
    (h : ratPos.nn (ratR.add L (ratR.neg (ratR.mul lam x)))) :
    ratPos.nn (ratR.add (ratR.mul L (invQ lam)) (ratR.neg x)) := by
  have h1 : ratR.mul lam (invQ lam) = ratR.one := mul_invQ lam hl0
  have hv := nn_inv' lam hl
  generalize invQ lam = v at h1 hv
  have e : ratR.add (ratR.mul L v) (ratR.neg x) = ratR.mul v (ratR.add L (ratR.neg (ratR.mul lam x))) := by
    calc ratR.add (ratR.mul L v) (ratR.neg x)
        = ratR.add (ratR.mul L v) (ratR.neg (ratR.mul (ratR.mul lam v) x)) := by
          rw [h1]
          lib_ring
      _ = _ := by lib_ring
  rw [e]
  exact ratPos.nn_mul _ _ hv h

/-- **Both signs.** -/
theorem scale_abs (L lam x : Q) (hl : ratPos.nn lam) (hl0 : lam ≠ zeroQ)
    (h1 : ratPos.nn (ratR.add L (ratR.neg (ratR.mul lam x))))
    (h2 : ratPos.nn (ratR.add L (ratR.mul lam x))) :
    ratPos.nn (ratR.add (ratR.mul L (invQ lam)) (ratR.neg x))
      ∧ ratPos.nn (ratR.add (ratR.mul L (invQ lam)) x) := by
  refine ⟨scale_back L lam x hl hl0 h1, ?_⟩
  have h2' : ratPos.nn (ratR.add L (ratR.neg (ratR.mul lam (ratR.neg x)))) := by
    have e : ratR.add L (ratR.neg (ratR.mul lam (ratR.neg x))) = ratR.add L (ratR.mul lam x) := by lib_ring
    rw [e]
    exact h2
  have r := scale_back L lam (ratR.neg x) hl hl0 h2'
  have e : ratR.add (ratR.mul L (invQ lam)) (ratR.neg (ratR.neg x)) = ratR.add (ratR.mul L (invQ lam)) x := by
    generalize invQ lam = v
    lib_ring
  rw [e] at r
  exact r

end ScaleBack

#print axioms ScaleBack.nn_inv'
#print axioms ScaleBack.scale_back
#print axioms ScaleBack.scale_abs
