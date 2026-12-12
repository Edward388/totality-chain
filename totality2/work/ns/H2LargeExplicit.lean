/-
  ns/H2LargeExplicit.lean — T37 (goal G859c2e, piece b): the absorption parameters of H2Large in closed form, over an
  ordered field with inverses. For S = ι²(k₁ + k₂(1 + 2)) ≠ 0 and ν ≠ 0, with
    e = ν²·S⁻¹,  D₁ = 16³Zb⁵·(9³·4e³)⁻¹,  D₂ = 16Zb⁵·(9·4e³)⁻¹,  D₃ = Zb³·(4e)⁻¹,
  the hypotheses H1, H2, H3 and ε ≤ ν² of H2Large.h2_large hold (h1_eq, h2_eq, h3_eq, eps_eq); so the local H² bound
  holds with D = ι²(k₁(D₁ + 8Zb²) + k₂(D₂ + 2D₃)), a polynomial in Zb, ι, ν⁻¹.

  Lean 4 core plus ns/ChooseAbsorb.
-/
import ns.ChooseAbsorb
import ns.ForceAgmonW
import ns.AgmonCollapse

namespace H2LargeExplicit
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge RootYoung AgmonAbsorb ChooseAbsorb

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one)

include O mul_inv in
/-- the inverse of a nonnegative nonzero element is nonnegative -/
theorem inv_nn (y : R) (h10 : K.one ≠ K.zero) (hy : O.nn y) (hy0 : y ≠ K.zero) : O.nn (inv y) := by
  cases O.total K.zero (inv y) with
  | inl h =>
    have ⟨d, hd, e⟩ := h
    have e' : d = inv y := by rw [← e]; lib_ring
    rw [← e']; exact hd
  | inr h =>
    have ⟨d, hd, e⟩ := h
    have hm := mul_inv y hy0
    have e2 : K.add K.one (K.mul y d) = K.zero := by
      calc K.add K.one (K.mul y d) = K.add (K.mul y (inv y)) (K.mul y d) := by rw [hm]
        _ = K.mul y (K.add (inv y) d) := by lib_ring
        _ = K.zero := by rw [e]; lib_ring
    exact absurd (nn_sum_zero K O _ _ (RatModel.nn_one' K O.toCone) (O.nn_mul _ _ hy hd) e2) h10

def Dfor (c m e Z : R) : R := K.mul (K.mul c Z) (inv (K.mul m (K.mul (four K) (c3 K e))))

include O mul_inv in
theorem dfor_nn (c m e Z : R) (h10 : K.one ≠ K.zero) (hc : O.nn c) (hm : O.nn m) (he : O.nn e) (hZ : O.nn Z)
    (hm0 : m ≠ K.zero) (he0 : e ≠ K.zero) : O.nn (Dfor K inv c m e Z) := by
  have hX : K.mul m (K.mul (four K) (c3 K e)) ≠ K.zero :=
    nz_mul K O _ _ hm0 (nz_mul K O _ _ (four_ne K O h10) (nz_mul K O _ _ (nz_mul K O _ _ he0 he0) he0))
  have nX : O.nn (K.mul m (K.mul (four K) (c3 K e))) :=
    O.nn_mul _ _ hm (O.nn_mul _ _ (four_nn K O) (O.nn_mul _ _ (O.nn_sq _) he))
  exact O.nn_mul _ _ (O.nn_mul _ _ hc hZ) (inv_nn K O inv mul_inv _ h10 nX hX)

include O mul_inv in
theorem h1_eq (e Zb : R) (h10 : K.one ≠ K.zero) (he : e ≠ K.zero) (h9 : castN K 9 ≠ K.zero) :
    Le K O.toCone (K.mul (c3 K (castN K 16)) (q5 K Zb))
      (K.mul (c3 K (castN K 9)) (K.mul (four K) (K.mul (c3 K e) (Dfor K inv (c3 K (castN K 16)) (c3 K (castN K 9)) e (q5 K Zb))))) :=
  choose_H K O inv mul_inv _ _ e _ h10 (nz_mul K O _ _ (nz_mul K O _ _ h9 h9) h9) he

include O mul_inv in
theorem h2_eq (e Zb : R) (h10 : K.one ≠ K.zero) (he : e ≠ K.zero) (h9 : castN K 9 ≠ K.zero) :
    Le K O.toCone (K.mul (castN K 16) (q5 K Zb))
      (K.mul (castN K 9) (K.mul (four K) (K.mul (c3 K e) (Dfor K inv (castN K 16) (castN K 9) e (q5 K Zb))))) :=
  choose_H K O inv mul_inv _ _ e _ h10 h9 he

include O mul_inv in
theorem h3_eq (e Zb : R) (h10 : K.one ≠ K.zero) (he : e ≠ K.zero) :
    Le K O.toCone (c3 K Zb) (K.mul (four K) (K.mul e (K.mul (c3 K Zb) (inv (K.mul (four K) e))))) := by
  have hX : K.mul (four K) e ≠ K.zero := nz_mul K O _ _ (four_ne K O h10) he
  have f := fill K inv mul_inv _ (c3 K Zb) hX
  refine ⟨K.zero, O.nn_zero, ?_⟩
  calc K.add (c3 K Zb) K.zero = c3 K Zb := by lib_ring
    _ = K.mul (K.mul (four K) e) (K.mul (c3 K Zb) (inv (K.mul (four K) e))) := f.symm
    _ = _ := by lib_ring

include O mul_inv in
/-- **The absorption parameters of H2Large exist (in closed form).** -/
theorem params (ι ν Zb : R) (h10 : K.one ≠ K.zero) (hν0 : ν ≠ K.zero) (hZb : O.nn Zb) (h9 : castN K 9 ≠ K.zero)
    (S : R) (hS : S = K.mul (K.mul ι ι) (K.add (AgmonCollapse.k1 K (castN K 3) (castN K 9) (castN K 108))
      (K.mul (AgmonCollapse.k2 K (castN K 9) (castN K 108)) (K.add K.one (castN K 2)))))
    (hSn : O.nn S) (hS0 : S ≠ K.zero) :
    ∃ e D1 D2 D3 : R, O.nn e ∧ O.nn D1 ∧ O.nn D2 ∧ O.nn D3 ∧
      Le K O.toCone (K.mul (c3 K (castN K 16)) (q5 K Zb)) (K.mul (c3 K (castN K 9)) (K.mul (four K) (K.mul (c3 K e) D1))) ∧
      Le K O.toCone (K.mul (castN K 16) (q5 K Zb)) (K.mul (castN K 9) (K.mul (four K) (K.mul (c3 K e) D2))) ∧
      Le K O.toCone (c3 K Zb) (K.mul (four K) (K.mul e D3)) ∧
      Le K O.toCone (K.mul (K.mul ι ι) (K.add (K.mul (AgmonCollapse.k1 K (castN K 3) (castN K 9) (castN K 108)) e)
        (K.mul (AgmonCollapse.k2 K (castN K 9) (castN K 108)) (K.add e (K.mul (castN K 2) e))))) (K.mul ν ν) := by
  have hiS : inv S ≠ K.zero := by
    intro h; have m := mul_inv S hS0; rw [h] at m; exact h10 (by rw [← m]; lib_ring)
  have he0 : K.mul (K.mul ν ν) (inv S) ≠ K.zero := nz_mul K O _ _ (nz_mul K O _ _ hν0 hν0) hiS
  have hen : O.nn (K.mul (K.mul ν ν) (inv S)) := O.nn_mul _ _ (O.nn_sq ν) (inv_nn K O inv mul_inv S h10 hSn hS0)
  have n16 := RatModel.nn_cast K O.toCone 16
  have n9 := RatModel.nn_cast K O.toCone 9
  have hZ5 : O.nn (q5 K Zb) := O.nn_mul _ _ hZb (O.nn_mul _ _ (O.nn_sq _) (O.nn_sq _))
  have hX3 : K.mul (four K) (K.mul (K.mul ν ν) (inv S)) ≠ K.zero := nz_mul K O _ _ (four_ne K O h10) he0
  refine ⟨K.mul (K.mul ν ν) (inv S),
    Dfor K inv (c3 K (castN K 16)) (c3 K (castN K 9)) (K.mul (K.mul ν ν) (inv S)) (q5 K Zb),
    Dfor K inv (castN K 16) (castN K 9) (K.mul (K.mul ν ν) (inv S)) (q5 K Zb),
    K.mul (c3 K Zb) (inv (K.mul (four K) (K.mul (K.mul ν ν) (inv S)))), hen,
    dfor_nn K O inv mul_inv _ _ _ _ h10 (O.nn_mul _ _ (O.nn_sq _) n16) (O.nn_mul _ _ (O.nn_sq _) n9) hen hZ5
      (nz_mul K O _ _ (nz_mul K O _ _ h9 h9) h9) he0,
    dfor_nn K O inv mul_inv _ _ _ _ h10 n16 n9 hen hZ5 h9 he0,
    O.nn_mul _ _ (O.nn_mul _ _ (O.nn_sq _) hZb)
      (inv_nn K O inv mul_inv _ h10 (O.nn_mul _ _ (four_nn K O) hen) hX3),
    h1_eq K O inv mul_inv _ Zb h10 he0 h9, h2_eq K O inv mul_inv _ Zb h10 he0 h9, h3_eq K O inv mul_inv _ Zb h10 he0, ?_⟩
  have c := choose_eps K O inv mul_inv S ν hS0
  refine le_trans' K O.toCone _ _ _ (ForceAgmonW.le_eq K O _ _ ?_) c
  rw [hS]; lib_ring

end Gen

end H2LargeExplicit

#print axioms H2LargeExplicit.inv_nn
#print axioms H2LargeExplicit.dfor_nn
#print axioms H2LargeExplicit.h1_eq
#print axioms H2LargeExplicit.h2_eq
#print axioms H2LargeExplicit.h3_eq
#print axioms H2LargeExplicit.params
