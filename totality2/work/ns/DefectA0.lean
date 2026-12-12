/-
  ns/DefectA0.lean — T37 cycle 1085 (goal G717, piece a): the viscous part of the one-step/two-step defect. Over an
  ordered ring without zero divisors, for x ≥ 0 and c = (1 + 2x)(1 + x)²:
    c_ge_x        x ≤ c
    defect_a0     c·y = x²·a₀  ⇒  y² ≤ x²·a₀²
  (c²y² = x⁴a₀² ≤ x²c²a₀², cancel c² ≠ 0). With x = kνw this bounds the a₀-term of StepHalf.half_defect by
  k²ν²w²|a₀|², i.e. Z-energy ≤ k²ν²·Σw³|a₀|² = k²ν²B (EnstH2 controls Σ_t k B_t).

  Lean 4 core plus ns/EnstGlobal (le_of_mul_le), ns/EnstLocal (sq_mono), lib/RingTac.
-/
import ns.EnstGlobal
import ns.EnstLocal
import ns.ForceSob

namespace DefectA0
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge EnstGlobal

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)

def cc (x : R) : R := K.mul (K.add K.one (K.add x x)) (K.mul (K.add K.one x) (K.add K.one x))

def k2 : R := K.add K.one K.one
def k3 : R := K.add (k2 K) K.one
def k4 : R := K.add (k2 K) (k2 K)
def k5 : R := K.add (k4 K) K.one

theorem kn (h1 : O.nn K.one) : O.nn (k2 K) ∧ O.nn (k3 K) ∧ O.nn (k4 K) ∧ O.nn (k5 K) := by
  have a : O.nn (k2 K) := O.nn_add _ _ h1 h1
  have b : O.nn (k4 K) := O.nn_add _ _ a a
  exact ⟨a, O.nn_add _ _ a h1, b, O.nn_add _ _ b h1⟩

theorem c_ge_x (x : R) (hx : O.nn x) : Le K O.toCone x (cc K x) := by
  have ⟨n2, n3, _, n5⟩ := kn K O (RatModel.nn_one' K O.toCone)
  refine ⟨K.add K.one (K.add (K.mul (k3 K) x) (K.add (K.mul (k5 K) (K.mul x x)) (K.mul (k2 K) (K.mul (K.mul x x) x)))),
    O.nn_add _ _ (RatModel.nn_one' K O.toCone) (O.nn_add _ _ (O.nn_mul _ _ n3 hx)
      (O.nn_add _ _ (O.nn_mul _ _ n5 (O.nn_sq x)) (O.nn_mul _ _ n2 (O.nn_mul _ _ (O.nn_sq x) hx)))), ?_⟩
  unfold cc k5 k4 k3 k2; lib_ring

theorem cc_ne (x : R) (hx : O.nn x) (h10 : K.one ≠ K.zero) : cc K x ≠ K.zero := by
  have ⟨n2, _, n4, n5⟩ := kn K O (RatModel.nn_one' K O.toCone)
  intro e
  have h : Le K O.toCone K.one (cc K x) := by
    refine ⟨K.add (K.mul (k4 K) x) (K.add (K.mul (k5 K) (K.mul x x)) (K.mul (k2 K) (K.mul (K.mul x x) x))),
      O.nn_add _ _ (O.nn_mul _ _ n4 hx) (O.nn_add _ _ (O.nn_mul _ _ n5 (O.nn_sq x)) (O.nn_mul _ _ n2 (O.nn_mul _ _ (O.nn_sq x) hx))), ?_⟩
    unfold cc k5 k4 k2; lib_ring
  rw [e] at h
  have h2 : Le K O.toCone K.zero K.one := ⟨K.one, RatModel.nn_one' K O.toCone, by lib_ring⟩
  exact h10 (O.antisym _ _ h h2)

theorem defect_a0 (x y a0 : R) (hx : O.nn x) (h10 : K.one ≠ K.zero) (h : K.mul (cc K x) y = K.mul (K.mul x x) a0) :
    Le K O.toCone (K.mul y y) (K.mul (K.mul x x) (K.mul a0 a0)) := by
  have hc := c_ge_x K O x hx
  have hcn : O.nn (cc K x) := by
    cases hc with
    | intro d hd => rw [← hd.2]; exact O.nn_add _ _ hx hd.1
  have sq := EnstLocal.sq_mono K O _ _ hx hcn hc
  -- c²y² = x⁴a₀² ≤ c²x²a₀²
  have m := ForceSob.le_mul_right' K O.toCone sq (O.nn_mul _ _ (O.nn_sq x) (O.nn_sq a0))
  have e : K.mul (K.mul x x) (K.mul (K.mul x x) (K.mul a0 a0)) = K.mul (K.mul (cc K x) (cc K x)) (K.mul y y) := by
    calc _ = K.mul (K.mul (K.mul x x) a0) (K.mul (K.mul x x) a0) := by lib_ring
      _ = K.mul (K.mul (cc K x) y) (K.mul (cc K x) y) := by rw [h]
      _ = _ := by lib_ring
  rw [e] at m
  have ccne : K.mul (cc K x) (cc K x) ≠ K.zero := by
    intro z
    cases O.noZD _ _ z with
    | inl h' => exact cc_ne K O x hx h10 h'
    | inr h' => exact cc_ne K O x hx h10 h'
  exact le_of_mul_le K O _ _ _ (O.nn_sq _) ccne m

end Gen

end DefectA0

#print axioms DefectA0.kn
#print axioms DefectA0.c_ge_x
#print axioms DefectA0.cc_ne
#print axioms DefectA0.defect_a0
