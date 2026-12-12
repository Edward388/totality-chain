/-
  ns/DefectSplit.lean — T37 cycle 1095 (goal G717, piece b1): the scalar splitting of the one-step/two-step defect.
  Over an ordered ring without zero divisors, with x ≥ 0, c = (1 + 2x)(1 + x)², p = 1 + 2x + 2x²:
    p_le_c, one_le_c, x_le_csq   p ≤ c,  1 ≤ c,  x ≤ c²
    split3                        (A + B + C)² ≤ 3(A² + B² + C²)
    defect_split                  c·D = x²a₀ + k·p·M − k·x·N₁  ⇒  D² ≤ 3(x²a₀² + k²M² + k²·x·N₁²)
    half_split                    for the StepHalf scheme (x = kνw, M = N₀ − N₁):
                                  (a₁ − b₂)² ≤ 3(x²a₀² + k²(N₀ − N₁)² + k²·x·N₁²)
    defect_split4, half_split4    the same with x⁴a₀² in place of x²a₀² (1 ≤ c): the viscous part is O(k²) per step
  The three terms are O(k²)·B (viscous), k²·|N₀ − N₁|² = O(k⁴) (force Lipschitz, b₁ − a₀ = O(k)), and
  k³ν·w|N₁|² (controlled by the H³ force bound ForceH3 and EnstH3).

  Lean 4 core plus ns/DefectA0, ns/StepHalf, ns/EnstGlobal, ns/EnstLocal, ns/TruncRate.
-/
import ns.DefectA0
import ns.StepHalf
import ns.TruncRate

namespace DefectSplit
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge EnstGlobal DefectA0

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)

def pp (x : R) : R := K.add (K.add K.one (K.add x x)) (K.add (K.mul x x) (K.mul x x))

theorem p_le_c (x : R) (hx : O.nn x) : Le K O.toCone (pp K x) (cc K x) := by
  have ⟨n2, n3, _, _⟩ := kn K O (RatModel.nn_one' K O.toCone)
  refine ⟨K.add (K.add x x) (K.add (K.mul (k3 K) (K.mul x x)) (K.mul (k2 K) (K.mul (K.mul x x) x))),
    O.nn_add _ _ (O.nn_add _ _ hx hx) (O.nn_add _ _ (O.nn_mul _ _ n3 (O.nn_sq x)) (O.nn_mul _ _ n2 (O.nn_mul _ _ (O.nn_sq x) hx))), ?_⟩
  unfold pp cc k3 k2; lib_ring

theorem one_le_c (x : R) (hx : O.nn x) : Le K O.toCone K.one (cc K x) := by
  have ⟨n2, _, n4, n5⟩ := kn K O (RatModel.nn_one' K O.toCone)
  refine ⟨K.add (K.mul (k4 K) x) (K.add (K.mul (k5 K) (K.mul x x)) (K.mul (k2 K) (K.mul (K.mul x x) x))),
    O.nn_add _ _ (O.nn_mul _ _ n4 hx) (O.nn_add _ _ (O.nn_mul _ _ n5 (O.nn_sq x)) (O.nn_mul _ _ n2 (O.nn_mul _ _ (O.nn_sq x) hx))), ?_⟩
  unfold cc k5 k4 k2; lib_ring

theorem x_le_csq (x : R) (hx : O.nn x) : Le K O.toCone x (K.mul (cc K x) (cc K x)) := by
  have h1 := one_le_c K O x hx
  have hcn : O.nn (cc K x) := TruncRate.nn_of_le K O _ _ (RatModel.nn_one' K O.toCone) h1
  have m := le_mul_nn K O.toCone (cc K x) _ _ hcn h1
  refine le_trans' K O.toCone _ _ _ (c_ge_x K O x hx) (le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, ?_⟩ m)
  show K.add (cc K x) K.zero = K.mul (cc K x) K.one
  lib_ring

theorem split3 (A B C : R) :
    Le K O.toCone (K.mul (K.add (K.add A B) C) (K.add (K.add A B) C))
      (K.mul (k3 K) (K.add (K.add (K.mul A A) (K.mul B B)) (K.mul C C))) :=
  ⟨K.add (K.add (K.mul (K.add A (K.neg B)) (K.add A (K.neg B))) (K.mul (K.add B (K.neg C)) (K.add B (K.neg C))))
      (K.mul (K.add A (K.neg C)) (K.add A (K.neg C))),
    O.nn_add _ _ (O.nn_add _ _ (O.nn_sq _) (O.nn_sq _)) (O.nn_sq _),
    by unfold k3 k2; lib_ring⟩

theorem defect_split (x k a0 M N1 D : R) (hx : O.nn x) (h10 : K.one ≠ K.zero)
    (h : K.mul (cc K x) D = K.add (K.add (K.mul (K.mul x x) a0) (K.mul (K.mul k (pp K x)) M)) (K.neg (K.mul (K.mul k x) N1))) :
    Le K O.toCone (K.mul D D)
      (K.mul (k3 K) (K.add (K.add (K.mul (K.mul x x) (K.mul a0 a0)) (K.mul (K.mul k k) (K.mul M M)))
        (K.mul (K.mul k k) (K.mul x (K.mul N1 N1))))) := by
  have ⟨_, n3, _, _⟩ := kn K O (RatModel.nn_one' K O.toCone)
  have hc1 := one_le_c K O x hx
  have hcn : O.nn (cc K x) := TruncRate.nn_of_le K O _ _ (RatModel.nn_one' K O.toCone) hc1
  have hpn : O.nn (pp K x) := O.nn_add _ _ (O.nn_add _ _ (RatModel.nn_one' K O.toCone) (O.nn_add _ _ hx hx)) (O.nn_add _ _ (O.nn_sq x) (O.nn_sq x))
  have bA := ForceSob.le_mul_right' K O.toCone (EnstLocal.sq_mono K O _ _ hx hcn (c_ge_x K O x hx))
    (O.nn_mul _ _ (O.nn_sq x) (O.nn_sq a0))
  have bB := ForceSob.le_mul_right' K O.toCone (EnstLocal.sq_mono K O _ _ hpn hcn (p_le_c K O x hx))
    (O.nn_mul _ _ (O.nn_sq k) (O.nn_sq M))
  have bC := ForceSob.le_mul_right' K O.toCone (le_mul_nn K O.toCone x _ _ hx (x_le_csq K O x hx))
    (O.nn_mul _ _ (O.nn_sq k) (O.nn_sq N1))
  have S3 := le_mul_nn K O.toCone (k3 K) _ _ n3 (le_add' K O.toCone _ _ _ _ (le_add' K O.toCone _ _ _ _ bA bB) bC)
  have sp := split3 K O (K.mul (K.mul x x) a0) (K.mul (K.mul k (pp K x)) M) (K.neg (K.mul (K.mul k x) N1))
  have e1 : K.mul (K.mul (cc K x) (cc K x)) (K.mul D D)
      = K.mul (K.add (K.add (K.mul (K.mul x x) a0) (K.mul (K.mul k (pp K x)) M)) (K.neg (K.mul (K.mul k x) N1)))
          (K.add (K.add (K.mul (K.mul x x) a0) (K.mul (K.mul k (pp K x)) M)) (K.neg (K.mul (K.mul k x) N1))) := by
    rw [← h]; lib_ring
  have T1 : Le K O.toCone (K.mul (K.mul (cc K x) (cc K x)) (K.mul D D))
      (K.mul (k3 K) (K.add (K.add (K.mul (K.mul x x) (K.mul (K.mul x x) (K.mul a0 a0)))
        (K.mul (K.mul (pp K x) (pp K x)) (K.mul (K.mul k k) (K.mul M M))))
        (K.mul (K.mul x x) (K.mul (K.mul k k) (K.mul N1 N1))))) := by
    rw [e1]
    refine le_trans' K O.toCone _ _ _ sp ⟨K.zero, O.nn_zero, ?_⟩
    lib_ring
  have T2 := le_trans' K O.toCone _ _ _ T1 S3
  have T : Le K O.toCone (K.mul (K.mul (cc K x) (cc K x)) (K.mul D D))
      (K.mul (K.mul (cc K x) (cc K x)) (K.mul (k3 K) (K.add (K.add (K.mul (K.mul x x) (K.mul a0 a0)) (K.mul (K.mul k k) (K.mul M M)))
        (K.mul (K.mul k k) (K.mul x (K.mul N1 N1)))))) := by
    refine le_trans' K O.toCone _ _ _ T2 ⟨K.zero, O.nn_zero, ?_⟩
    lib_ring
  have ccne : K.mul (cc K x) (cc K x) ≠ K.zero := by
    intro z
    cases O.noZD _ _ z with
    | inl h' => exact cc_ne K O x hx h10 h'
    | inr h' => exact cc_ne K O x hx h10 h'
  exact le_of_mul_le K O _ _ _ (O.nn_sq _) ccne T

theorem half_split (k ν w a0 a1 b1 b2 N0 N1 : R) (hk : O.nn k) (hν : O.nn ν) (hw : O.nn w) (h10 : K.one ≠ K.zero)
    (h1 : K.mul (K.add K.one (K.mul (K.mul (K.add k k) ν) w)) a1 = K.add a0 (K.mul (K.add k k) N0))
    (h2 : K.mul (K.add K.one (K.mul (K.mul k ν) w)) b1 = K.add a0 (K.mul k N0))
    (h3 : K.mul (K.add K.one (K.mul (K.mul k ν) w)) b2 = K.add b1 (K.mul k N1)) :
    Le K O.toCone (K.mul (K.add a1 (K.neg b2)) (K.add a1 (K.neg b2)))
      (K.mul (k3 K) (K.add (K.add (K.mul (K.mul (K.mul (K.mul k ν) w) (K.mul (K.mul k ν) w)) (K.mul a0 a0))
          (K.mul (K.mul k k) (K.mul (K.add N0 (K.neg N1)) (K.add N0 (K.neg N1)))))
        (K.mul (K.mul k k) (K.mul (K.mul (K.mul k ν) w) (K.mul N1 N1))))) := by
  have hx : O.nn (K.mul (K.mul k ν) w) := O.nn_mul _ _ (O.nn_mul _ _ hk hν) hw
  have e := StepHalf.half_defect K k ν w a0 a1 b1 b2 N0 N1 h1 h2 h3
  refine defect_split K O _ k a0 _ N1 _ hx h10 ?_
  have e2 : K.mul (K.mul (K.add k k) ν) w = K.add (K.mul (K.mul k ν) w) (K.mul (K.mul k ν) w) := by lib_ring
  rw [e2] at e
  generalize K.mul (K.mul k ν) w = x at e ⊢
  unfold cc pp
  calc _ = K.mul (K.mul (K.add K.one (K.add x x)) (K.mul (K.add K.one x) (K.add K.one x))) (K.add a1 (K.neg b2)) := by lib_ring
    _ = _ := e
    _ = _ := by lib_ring

theorem defect_split4 (x k a0 M N1 D : R) (hx : O.nn x) (h10 : K.one ≠ K.zero)
    (h : K.mul (cc K x) D = K.add (K.add (K.mul (K.mul x x) a0) (K.mul (K.mul k (pp K x)) M)) (K.neg (K.mul (K.mul k x) N1))) :
    Le K O.toCone (K.mul D D)
      (K.mul (k3 K) (K.add (K.add (K.mul (K.mul x x) (K.mul (K.mul x x) (K.mul a0 a0))) (K.mul (K.mul k k) (K.mul M M)))
        (K.mul (K.mul k k) (K.mul x (K.mul N1 N1))))) := by
  have ⟨_, n3, _, _⟩ := kn K O (RatModel.nn_one' K O.toCone)
  have hc1 := one_le_c K O x hx
  have hcn : O.nn (cc K x) := TruncRate.nn_of_le K O _ _ (RatModel.nn_one' K O.toCone) hc1
  have hpn : O.nn (pp K x) := O.nn_add _ _ (O.nn_add _ _ (RatModel.nn_one' K O.toCone) (O.nn_add _ _ hx hx)) (O.nn_add _ _ (O.nn_sq x) (O.nn_sq x))
  have bA := ForceSob.le_mul_right' K O.toCone (EnstLocal.sq_mono K O _ _ (RatModel.nn_one' K O.toCone) hcn hc1)
    (O.nn_mul _ _ (O.nn_sq x) (O.nn_mul _ _ (O.nn_sq x) (O.nn_sq a0)))
  have bB := ForceSob.le_mul_right' K O.toCone (EnstLocal.sq_mono K O _ _ hpn hcn (p_le_c K O x hx))
    (O.nn_mul _ _ (O.nn_sq k) (O.nn_sq M))
  have bC := ForceSob.le_mul_right' K O.toCone (le_mul_nn K O.toCone x _ _ hx (x_le_csq K O x hx))
    (O.nn_mul _ _ (O.nn_sq k) (O.nn_sq N1))
  have S3 := le_mul_nn K O.toCone (k3 K) _ _ n3 (le_add' K O.toCone _ _ _ _ (le_add' K O.toCone _ _ _ _ bA bB) bC)
  have sp := split3 K O (K.mul (K.mul x x) a0) (K.mul (K.mul k (pp K x)) M) (K.neg (K.mul (K.mul k x) N1))
  have e1 : K.mul (K.mul (cc K x) (cc K x)) (K.mul D D)
      = K.mul (K.add (K.add (K.mul (K.mul x x) a0) (K.mul (K.mul k (pp K x)) M)) (K.neg (K.mul (K.mul k x) N1)))
          (K.add (K.add (K.mul (K.mul x x) a0) (K.mul (K.mul k (pp K x)) M)) (K.neg (K.mul (K.mul k x) N1))) := by
    rw [← h]; lib_ring
  have T1 : Le K O.toCone (K.mul (K.mul (cc K x) (cc K x)) (K.mul D D))
      (K.mul (k3 K) (K.add (K.add (K.mul (K.mul K.one K.one) (K.mul (K.mul x x) (K.mul (K.mul x x) (K.mul a0 a0))))
        (K.mul (K.mul (pp K x) (pp K x)) (K.mul (K.mul k k) (K.mul M M))))
        (K.mul (K.mul x x) (K.mul (K.mul k k) (K.mul N1 N1))))) := by
    rw [e1]
    refine le_trans' K O.toCone _ _ _ sp ⟨K.zero, O.nn_zero, ?_⟩
    lib_ring
  have T2 := le_trans' K O.toCone _ _ _ T1 S3
  have T : Le K O.toCone (K.mul (K.mul (cc K x) (cc K x)) (K.mul D D))
      (K.mul (K.mul (cc K x) (cc K x)) (K.mul (k3 K) (K.add (K.add (K.mul (K.mul x x) (K.mul (K.mul x x) (K.mul a0 a0))) (K.mul (K.mul k k) (K.mul M M)))
        (K.mul (K.mul k k) (K.mul x (K.mul N1 N1)))))) := by
    refine le_trans' K O.toCone _ _ _ T2 ⟨K.zero, O.nn_zero, ?_⟩
    lib_ring
  have ccne : K.mul (cc K x) (cc K x) ≠ K.zero := by
    intro z
    cases O.noZD _ _ z with
    | inl h' => exact cc_ne K O x hx h10 h'
    | inr h' => exact cc_ne K O x hx h10 h'
  exact le_of_mul_le K O _ _ _ (O.nn_sq _) ccne T

theorem half_split4 (k ν w a0 a1 b1 b2 N0 N1 : R) (hk : O.nn k) (hν : O.nn ν) (hw : O.nn w) (h10 : K.one ≠ K.zero)
    (h1 : K.mul (K.add K.one (K.mul (K.mul (K.add k k) ν) w)) a1 = K.add a0 (K.mul (K.add k k) N0))
    (h2 : K.mul (K.add K.one (K.mul (K.mul k ν) w)) b1 = K.add a0 (K.mul k N0))
    (h3 : K.mul (K.add K.one (K.mul (K.mul k ν) w)) b2 = K.add b1 (K.mul k N1)) :
    Le K O.toCone (K.mul (K.add a1 (K.neg b2)) (K.add a1 (K.neg b2)))
      (K.mul (k3 K) (K.add (K.add (K.mul (K.mul (K.mul (K.mul k ν) w) (K.mul (K.mul k ν) w)) (K.mul (K.mul (K.mul (K.mul k ν) w) (K.mul (K.mul k ν) w)) (K.mul a0 a0)))
          (K.mul (K.mul k k) (K.mul (K.add N0 (K.neg N1)) (K.add N0 (K.neg N1)))))
        (K.mul (K.mul k k) (K.mul (K.mul (K.mul k ν) w) (K.mul N1 N1))))) := by
  have hx : O.nn (K.mul (K.mul k ν) w) := O.nn_mul _ _ (O.nn_mul _ _ hk hν) hw
  have e := StepHalf.half_defect K k ν w a0 a1 b1 b2 N0 N1 h1 h2 h3
  refine defect_split4 K O _ k a0 _ N1 _ hx h10 ?_
  have e2 : K.mul (K.mul (K.add k k) ν) w = K.add (K.mul (K.mul k ν) w) (K.mul (K.mul k ν) w) := by lib_ring
  rw [e2] at e
  generalize K.mul (K.mul k ν) w = x at e ⊢
  unfold cc pp
  calc _ = K.mul (K.mul (K.add K.one (K.add x x)) (K.mul (K.add K.one x) (K.add K.one x))) (K.add a1 (K.neg b2)) := by lib_ring
    _ = _ := e
    _ = _ := by lib_ring

end Gen

end DefectSplit

#print axioms DefectSplit.p_le_c
#print axioms DefectSplit.one_le_c
#print axioms DefectSplit.x_le_csq
#print axioms DefectSplit.split3
#print axioms DefectSplit.defect_split
#print axioms DefectSplit.half_split
#print axioms DefectSplit.defect_split4
#print axioms DefectSplit.half_split4
