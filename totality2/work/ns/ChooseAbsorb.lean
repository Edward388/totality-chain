/-
  ns/ChooseAbsorb.lean — T37 (goal G859c2e): explicit choices of the absorption parameters of H2Large, over an
  ordered field with inverses. For X ≠ 0 the choice D = Y·X⁻¹ makes X·D = Y (fill), products of nonzero elements are
  nonzero (nz_mul), and 4 ≠ 0 (four_ne); so with e = ν²·S⁻¹ (S = ι²(k₁ + k₂(1 + 2)) ≠ 0) and
  D₁ = 16³Zb⁵·(9³·4e³)⁻¹, D₂ = 16Zb⁵·(9·4e³)⁻¹, D₃ = Zb³·(4e)⁻¹ the hypotheses H1–H3 of H2Large hold with equality.

  Lean 4 core plus ns/AgmonAbsorb.
-/
import ns.AgmonAbsorb

namespace ChooseAbsorb
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge RootYoung AgmonAbsorb

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one)

include mul_inv in
theorem fill (X Y : R) (hX : X ≠ K.zero) : K.mul X (K.mul Y (inv X)) = Y := by
  have e := mul_inv X hX
  calc K.mul X (K.mul Y (inv X)) = K.mul Y (K.mul X (inv X)) := by lib_ring
    _ = Y := by rw [e]; lib_ring

include O in
theorem nz_mul (x y : R) (hx : x ≠ K.zero) (hy : y ≠ K.zero) : K.mul x y ≠ K.zero := by
  intro h
  cases O.noZD _ _ h with
  | inl h1 => exact hx h1
  | inr h1 => exact hy h1

include O in
theorem four_ne (h10 : K.one ≠ K.zero) : four K ≠ K.zero := by
  intro h
  have n1 : O.nn K.one := RatModel.nn_one' K O.toCone
  have n3 : O.nn (K.add (K.add K.one K.one) K.one) := O.nn_add _ _ (O.nn_add _ _ n1 n1) n1
  have e : K.add K.one (K.add (K.add K.one K.one) K.one) = K.zero := by
    rw [← h]; unfold four; lib_ring
  exact h10 (nn_sum_zero K O _ _ n1 n3 e)

include O mul_inv in
/-- H1-type hypothesis with equality: c·Z ≤ m·(4·(e³·D)) for D = c·Z·(m·4e³)⁻¹ -/
theorem choose_H (c m e Z : R) (h10 : K.one ≠ K.zero) (hm : m ≠ K.zero) (he : e ≠ K.zero) :
    Le K O.toCone (K.mul c Z)
      (K.mul m (K.mul (four K) (K.mul (c3 K e) (K.mul (K.mul c Z) (inv (K.mul m (K.mul (four K) (c3 K e)))))))) := by
  have hX : K.mul m (K.mul (four K) (c3 K e)) ≠ K.zero :=
    nz_mul K O _ _ hm (nz_mul K O _ _ (four_ne K O h10) (nz_mul K O _ _ (nz_mul K O _ _ he he) he))
  have f := fill K inv mul_inv _ (K.mul c Z) hX
  refine ⟨K.zero, O.nn_zero, ?_⟩
  calc K.add (K.mul c Z) K.zero = K.mul c Z := by lib_ring
    _ = K.mul (K.mul m (K.mul (four K) (c3 K e))) (K.mul (K.mul c Z) (inv (K.mul m (K.mul (four K) (c3 K e))))) := f.symm
    _ = _ := by lib_ring

include O mul_inv in
/-- the choice e = ν²·S⁻¹ gives S·e ≤ ν² (with equality) -/
theorem choose_eps (S ν : R) (hS : S ≠ K.zero) :
    Le K O.toCone (K.mul S (K.mul (K.mul ν ν) (inv S))) (K.mul ν ν) := by
  rw [fill K inv mul_inv S (K.mul ν ν) hS]
  exact le_refl' K O.toCone _

end Gen

end ChooseAbsorb

#print axioms ChooseAbsorb.fill
#print axioms ChooseAbsorb.nz_mul
#print axioms ChooseAbsorb.four_ne
#print axioms ChooseAbsorb.choose_H
#print axioms ChooseAbsorb.choose_eps
