/-
  ns/C2Choose.lean — T37 goal G795-C3L-3d-5 (the β input): the constant C₂(R_c, t₀) of ns/EnstLocalGalerkin can be
  made as small as wanted. Over an Archimedean ordered field with inverses, for Zb ≥ 0 and Y ≥ 0 with Y·Y⁻¹ = 1
  there are R_c, t₀ with cc(ι, C₂(R_c, t₀))·Zb ≤ Y + Y: choose R_c for the 135/(R_c+1) part, then t₀ for
  R_c³/(t₀+1)² (KapChoose.part). With 2·2·(Y + Y) ≤ ν² this gives both window inputs of ns/CloseWindowA
  (hβ4 and choice).
    c2_choose, c2_window
  Lean 4 core plus ns/EnstLocalGalerkin, ns/KapChoose.
-/
import ns.EnstLocalGalerkin
import ns.KapChoose

namespace C2Choose
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge LatticeSum CubeCount ForceTwoScale EnstLocalGalerkin
  KapChoose

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
/-- **C₂ is small for suitable R_c, t₀.** -/
theorem c2_choose (arch : ∀ x : R, ∃ n : Nat, Le K O.toCone x (castN K n)) (ι Zb Y iY : R) (hZb : O.nn Zb)
    (hY : O.nn Y) (hYi : K.mul Y iY = K.one) :
    ∃ Rc t0 : Nat, Le K O.toCone (K.mul (cc K ι (C2 K inv Rc t0)) Zb) (K.add Y Y) := by
  have n2 : O.nn (K.add K.one K.one) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
  have nc : O.nn (K.mul (K.add K.one K.one) (K.mul ι ι)) := O.nn_mul _ _ n2 (O.nn_sq ι)
  generalize hc : K.mul (K.add K.one K.one) (K.mul ι ι) = c at nc
  obtain ⟨Rc, h1⟩ := part K O inv mul_inv h10 arch (K.mul (K.mul c (castN K 135)) Zb) Y iY hY hYi
  have nq : O.nn (castN K (cube Rc)) := RatModel.nn_cast K O.toCone _
  obtain ⟨t0, h2⟩ := part K O inv mul_inv h10 arch (K.mul (K.mul c (castN K (cube Rc))) Zb) Y iY hY hYi
  refine ⟨Rc, t0, ?_⟩
  have ns : O.nn (iv K inv (t0 + 1)) := iv_nn K O inv mul_inv h10 t0
  have b2 := le_trans' K O.toCone _ _ _
    (le_mul_nn K O.toCone _ _ _ (O.nn_mul _ _ (O.nn_mul _ _ nc nq) hZb)
      (sq_le K O _ ns (iv_le_one K O inv mul_inv h10 t0))) h2
  have S := le_add' K O.toCone _ _ _ _ b2 h1
  refine le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, ?_⟩ S
  show K.add (K.mul (K.mul (K.mul (K.add K.one K.one) (K.mul ι ι))
    (K.add (K.mul (castN K (cube Rc)) (K.mul (iv K inv (t0 + 1)) (iv K inv (t0 + 1))))
      (K.mul (castN K 135) (iv K inv (Rc + 1))))) Zb) K.zero = _
  rw [hc]
  generalize iv K inv (t0 + 1) = s
  generalize iv K inv (Rc + 1) = w
  generalize castN K (cube Rc) = q
  generalize castN K 135 = f
  lib_ring

include mul_inv h10 in
/-- **Both β inputs of the window (CloseWindowA hβ4 and choice) for suitable R_c, t₀.** -/
theorem c2_window (arch : ∀ x : R, ∃ n : Nat, Le K O.toCone x (castN K n)) (ι Zb Y iY ν : R) (hZb : O.nn Zb)
    (hY : O.nn Y) (hYi : K.mul Y iY = K.one)
    (hY8 : Le K O.toCone (K.mul (K.add K.one K.one) (K.mul (K.add K.one K.one) (K.add Y Y))) (K.mul ν ν)) :
    ∃ Rc t0 : Nat,
      Le K O.toCone (K.mul (K.add K.one K.one) (K.mul (K.add K.one K.one) (K.mul (cc K ι (C2 K inv Rc t0)) Zb)))
        (K.mul ν ν) ∧
      Le K O.toCone (K.mul (cc K ι (C2 K inv Rc t0)) Zb) (K.mul ν ν) := by
  obtain ⟨Rc, t0, h⟩ := c2_choose K O inv mul_inv h10 arch ι Zb Y iY hZb hY hYi
  have n2 : O.nn (K.add K.one K.one) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
  have h4 := le_trans' K O.toCone _ _ _
    (le_mul_nn K O.toCone _ _ _ n2 (le_mul_nn K O.toCone _ _ _ n2 h)) hY8
  refine ⟨Rc, t0, h4, ?_⟩
  have n2 : O.nn (K.add K.one K.one) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
  have nC : O.nn (C2 K inv Rc t0) :=
    O.nn_add _ _ (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _)
        (O.nn_mul _ _ (iv_nn K O inv mul_inv h10 t0) (iv_nn K O inv mul_inv h10 t0)))
      (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) (iv_nn K O inv mul_inv h10 Rc))
  have nx : O.nn (K.mul (cc K ι (C2 K inv Rc t0)) Zb) :=
    O.nn_mul _ _ (O.nn_mul _ _ (O.nn_mul _ _ n2 (O.nn_sq ι)) nC) hZb
  generalize K.mul (cc K ι (C2 K inv Rc t0)) Zb = x at nx h4
  have d : O.nn (K.add x (K.add x x)) := O.nn_add _ _ nx (O.nn_add _ _ nx nx)
  refine le_trans' K O.toCone _ _ _ ⟨K.add x (K.add x x), d, ?_⟩ h4
  lib_ring

end Gen
end C2Choose

#print axioms C2Choose.c2_choose
#print axioms C2Choose.c2_window
