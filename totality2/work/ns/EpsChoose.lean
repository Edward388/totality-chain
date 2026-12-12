/-
  ns/EpsChoose.lean — T37 goal G795-C3L-3d-1: one choice of cutoffs making both closeness coefficients of
  ns/WindowClose small at once. κ₁(R_b, R′, t₁) and (R_b + 1)⁻² are antitone in R_b, so the cutoff of
  KapChoose.kap_choose (κ₁·X ≤ 3Y) and an Archimedean cutoff for (R_b + 1)⁻²·W ≤ Y can be added:
      ∃ R′ t₁ R_b,  κ₁(R_b, R′, t₁)·X ≤ 3Y  ∧  (R_b + 1)⁻²·W ≤ Y.
    le_add_c, iv2_anti, kap1_anti, iv2_small, eps_choose
  Lean 4 core plus ns/KapChoose, ns/LatticeTail.
-/
import ns.KapChoose
import ns.LatticeTail

namespace EpsChoose
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge LatticeSum ErrEps CubeCount ForceTwoScale

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

theorem le_add_c {x y : R} (h : Le K O.toCone x y) (z : R) : Le K O.toCone (K.add x z) (K.add y z) := by
  cases h with
  | intro d h =>
    refine ⟨d, h.1, ?_⟩
    rw [← h.2]
    lib_ring

include mul_inv h10 in
/-- (R_b + 1)⁻² is antitone -/
theorem iv2_anti (a b : Nat) (h : a ≤ b) :
    Le K O.toCone (K.mul (iv K inv (b + 1)) (iv K inv (b + 1))) (K.mul (iv K inv (a + 1)) (iv K inv (a + 1))) :=
  EnstLocal.sq_mono K O _ _ (iv_nn K O inv mul_inv h10 b) (iv_nn K O inv mul_inv h10 a)
    (LatticeTail.iv_anti K O inv mul_inv h10 a b h)

include mul_inv h10 in
/-- κ₁ is antitone in R_b -/
theorem kap1_anti (ι : R) (R' t1 a b : Nat) (h : a ≤ b) :
    Le K O.toCone (kap1 K inv ι b R' t1) (kap1 K inv ι a R' t1) := by
  have n2 : O.nn (K.add K.one K.one) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
  have nC : O.nn (K.mul (K.mul (K.add K.one K.one) (K.mul ι ι))
      (K.add (K.mul (castN K (cube R')) K.one) (K.mul (castN K 135) (iv K inv (R' + 1))))) :=
    O.nn_mul _ _ (O.nn_mul _ _ n2 (O.nn_sq ι))
      (O.nn_add _ _ (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) (RatModel.nn_one' K O.toCone))
        (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) (iv_nn K O inv mul_inv h10 R')))
  have m1 := le_mul_nn K O.toCone _ _ _ nC (iv2_anti K O inv mul_inv h10 a b h)
  have m2 := le_add_c K O m1 (K.mul (K.mul (K.add K.one K.one) (K.mul ι ι))
      (K.add (K.mul (castN K (cube R')) (K.mul (inv (castN K (t1 + 1))) (inv (castN K (t1 + 1)))))
        (K.mul (castN K 135) (iv K inv (R' + 1)))))
  have m3 := le_mul_nn K O.toCone _ _ _ n2 m2
  have e : ∀ c : Nat, kap1 K inv ι c R' t1 = K.mul (K.add K.one K.one) (K.add
      (K.mul (K.mul (K.mul (K.add K.one K.one) (K.mul ι ι))
        (K.add (K.mul (castN K (cube R')) K.one) (K.mul (castN K 135) (iv K inv (R' + 1)))))
        (K.mul (iv K inv (c + 1)) (iv K inv (c + 1))))
      (K.mul (K.mul (K.add K.one K.one) (K.mul ι ι))
        (K.add (K.mul (castN K (cube R')) (K.mul (inv (castN K (t1 + 1))) (inv (castN K (t1 + 1)))))
          (K.mul (castN K 135) (iv K inv (R' + 1)))))) := by
    intro c
    show K.mul (K.add K.one K.one) (K.add
      (K.mul (K.mul (K.add K.one K.one) (K.mul ι ι))
        (K.mul (K.add (K.mul (castN K (cube R')) K.one) (K.mul (castN K 135) (iv K inv (R' + 1))))
          (K.mul (iv K inv (c + 1)) (iv K inv (c + 1)))))
      (K.mul (K.mul (K.add K.one K.one) (K.mul ι ι))
        (K.add (K.mul (castN K (cube R')) (K.mul (inv (castN K (t1 + 1))) (inv (castN K (t1 + 1)))))
          (K.mul (castN K 135) (iv K inv (R' + 1)))))) = _
    generalize K.mul (K.add K.one K.one) (K.mul ι ι) = p
    generalize K.add (K.mul (castN K (cube R')) K.one) (K.mul (castN K 135) (iv K inv (R' + 1))) = q
    generalize K.mul (iv K inv (c + 1)) (iv K inv (c + 1)) = s
    lib_ring
  rw [e b, e a]
  exact m3

include mul_inv h10 in
/-- an Archimedean cutoff for (R_b + 1)⁻²·W ≤ Y -/
theorem iv2_small (arch : ∀ x : R, ∃ n : Nat, Le K O.toCone x (castN K n)) (W Y iY : R) (hW : O.nn W) (hY : O.nn Y)
    (hYi : K.mul Y iY = K.one) :
    ∃ n : Nat, Le K O.toCone (K.mul (K.mul (iv K inv (n + 1)) (iv K inv (n + 1))) W) Y := by
  obtain ⟨n, hn⟩ := KapChoose.part K O inv mul_inv h10 arch W Y iY hY hYi
  have s1 := KapChoose.sq_le K O _ (iv_nn K O inv mul_inv h10 n) (KapChoose.iv_le_one K O inv mul_inv h10 n)
  have m := ForceSob.le_mul_right' K O.toCone s1 hW
  have e : K.mul (iv K inv (n + 1)) W = K.mul W (iv K inv (n + 1)) := by
    generalize iv K inv (n + 1) = v
    lib_ring
  rw [e] at m
  exact ⟨n, le_trans' K O.toCone _ _ _ m hn⟩

include mul_inv h10 in
/-- **One cutoff choice for both coefficients: κ₁·X ≤ 3Y and (R_b + 1)⁻²·W ≤ Y.** -/
theorem eps_choose (arch : ∀ x : R, ∃ n : Nat, Le K O.toCone x (castN K n)) (ι X W Y iY : R) (hX : O.nn X)
    (hW : O.nn W) (hY : O.nn Y) (hYi : K.mul Y iY = K.one) :
    ∃ R' t1 Rb : Nat, Le K O.toCone (K.mul (kap1 K inv ι Rb R' t1) X) (K.add Y (K.add Y Y)) ∧
      Le K O.toCone (K.mul (K.mul (iv K inv (Rb + 1)) (iv K inv (Rb + 1))) W) Y := by
  obtain ⟨R', t1, R0, h0⟩ := KapChoose.kap_choose K O inv mul_inv h10 arch ι X Y iY hX hY hYi
  obtain ⟨R1, h1⟩ := iv2_small K O inv mul_inv h10 arch W Y iY hW hY hYi
  refine ⟨R', t1, R0 + R1, ?_, ?_⟩
  · exact le_trans' K O.toCone _ _ _
      (ForceSob.le_mul_right' K O.toCone (kap1_anti K O inv mul_inv h10 ι R' t1 R0 (R0 + R1) (Nat.le_add_right R0 R1)) hX) h0
  · have a := iv2_anti K O inv mul_inv h10 R1 (R0 + R1) (Nat.le_add_left R1 R0)
    exact le_trans' K O.toCone _ _ _ (ForceSob.le_mul_right' K O.toCone a hW) h1

end Gen

end EpsChoose

#print axioms EpsChoose.le_add_c
#print axioms EpsChoose.iv2_anti
#print axioms EpsChoose.kap1_anti
#print axioms EpsChoose.iv2_small
#print axioms EpsChoose.eps_choose
