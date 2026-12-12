/-
  ns/KapChoose.lean — G795-C3L-3c-1: the constant κ₁ of ns/ErrEps can be made as small as wanted. Over an ordered
  field with inverses that is Archimedean (ℚ is, ns/RatArch), for X ≥ 0 and Y ≥ 0 with Y·Y⁻¹ = 1 there are
  R′, t₁, R_b with κ₁(R_b, R′, t₁)·X ≤ 3Y: choose R′ for the 135/(R′+1) part, then t₁ for R′³/(t₁+1)², then R_b
  for C(R′)/(R_b+1)² (ChooseCutoff.small_inv at each step).
    scaleY, iv_le_one, sq_le, part, kap_choose
  Lean 4 core plus ns/ErrEps, ns/ChooseCutoff.
-/
import ns.ErrEps
import ns.ChooseCutoff

namespace KapChoose
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge LatticeSum ErrEps CubeCount ForceTwoScale

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

theorem scaleY (W v Y iY : R) (hY : O.nn Y) (hYi : K.mul Y iY = K.one)
    (h : Le K O.toCone (K.mul (K.mul W iY) v) K.one) : Le K O.toCone (K.mul W v) Y := by
  have m := le_mul_nn K O.toCone Y _ _ hY h
  have e : K.mul Y (K.mul (K.mul W iY) v) = K.mul (K.mul Y iY) (K.mul W v) := by lib_ring
  rw [e, hYi] at m
  have e1 : K.mul K.one (K.mul W v) = K.mul W v := by lib_ring
  have e2 : K.mul Y K.one = Y := by lib_ring
  rw [e1, e2] at m
  exact m

include mul_inv h10 in
theorem iv_le_one (n : Nat) : Le K O.toCone (iv K inv (n + 1)) K.one := by
  have c1 : Le K O.toCone K.one (castN K (n + 1)) := ⟨castN K n, RatModel.nn_cast K O.toCone n, rfl⟩
  have m := ChooseCutoff.small_inv K O inv mul_inv h10 K.one n c1
  have e : K.mul K.one (iv K inv (n + 1)) = iv K inv (n + 1) := by lib_ring
  rw [e] at m
  exact m

theorem sq_le (s : R) (hs : O.nn s) (h1 : Le K O.toCone s K.one) : Le K O.toCone (K.mul s s) s := by
  have m := le_mul_nn K O.toCone s _ _ hs h1
  have e : K.mul s K.one = s := by lib_ring
  rw [e] at m
  exact m

include mul_inv h10 in
/-- One Archimedean choice: W·(n+1)⁻¹ ≤ Y for some n. -/
theorem part (arch : ∀ x : R, ∃ n : Nat, Le K O.toCone x (castN K n)) (W Y iY : R) (hY : O.nn Y)
    (hYi : K.mul Y iY = K.one) : ∃ n : Nat, Le K O.toCone (K.mul W (iv K inv (n + 1))) Y := by
  have ⟨n, hn⟩ := arch (K.mul W iY)
  have h2 := le_trans' K O.toCone _ _ _ hn (RatModel.cast_mono K O.toCone n (n + 1) (Nat.le_succ n))
  exact ⟨n, scaleY K O W _ Y iY hY hYi (ChooseCutoff.small_inv K O inv mul_inv h10 _ n h2)⟩

include mul_inv h10 in
/-- **κ₁ is small for suitable cutoffs.** -/
theorem kap_choose (arch : ∀ x : R, ∃ n : Nat, Le K O.toCone x (castN K n)) (ι X Y iY : R) (hX : O.nn X)
    (hY : O.nn Y) (hYi : K.mul Y iY = K.one) :
    ∃ R' t1 Rb : Nat, Le K O.toCone (K.mul (kap1 K inv ι Rb R' t1) X) (K.add Y (K.add Y Y)) := by
  have n2 : O.nn (K.add K.one K.one) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
  have nc4 : O.nn (K.mul (K.add K.one K.one) (K.mul (K.add K.one K.one) (K.mul ι ι))) :=
    O.nn_mul _ _ n2 (O.nn_mul _ _ n2 (O.nn_sq ι))
  generalize hc4 : K.mul (K.add K.one K.one) (K.mul (K.add K.one K.one) (K.mul ι ι)) = c4 at nc4
  have n135 : O.nn (castN K 135) := RatModel.nn_cast K O.toCone 135
  obtain ⟨R', h1⟩ := part K O inv mul_inv h10 arch (K.mul (K.mul c4 (castN K 135)) X) Y iY hY hYi
  have nq : O.nn (castN K (cube R')) := RatModel.nn_cast K O.toCone _
  obtain ⟨t1, h2⟩ := part K O inv mul_inv h10 arch (K.mul (K.mul c4 (castN K (cube R'))) X) Y iY hY hYi
  have nw : O.nn (iv K inv (R' + 1)) := iv_nn K O inv mul_inv h10 R'
  have nC : O.nn (K.add (K.mul (castN K (cube R')) K.one) (K.mul (castN K 135) (iv K inv (R' + 1)))) :=
    O.nn_add _ _ (O.nn_mul _ _ nq (RatModel.nn_one' K O.toCone)) (O.nn_mul _ _ n135 nw)
  obtain ⟨Rb, h3⟩ := part K O inv mul_inv h10 arch
    (K.mul (K.mul c4 (K.add (K.mul (castN K (cube R')) K.one) (K.mul (castN K 135) (iv K inv (R' + 1))))) X) Y iY hY hYi
  refine ⟨R', t1, Rb, ?_⟩
  have ns : O.nn (iv K inv (t1 + 1)) := iv_nn K O inv mul_inv h10 t1
  have nv : O.nn (iv K inv (Rb + 1)) := iv_nn K O inv mul_inv h10 Rb
  have b2 := le_trans' K O.toCone _ _ _
    (le_mul_nn K O.toCone _ _ _ (O.nn_mul _ _ (O.nn_mul _ _ nc4 nq) hX)
      (sq_le K O _ ns (iv_le_one K O inv mul_inv h10 t1))) h2
  have b3 := le_trans' K O.toCone _ _ _
    (le_mul_nn K O.toCone _ _ _ (O.nn_mul _ _ (O.nn_mul _ _ nc4 nC) hX)
      (sq_le K O _ nv (iv_le_one K O inv mul_inv h10 Rb))) h3
  have S := le_add' K O.toCone _ _ _ _ b3 (le_add' K O.toCone _ _ _ _ b2 h1)
  refine le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, ?_⟩ S
  show K.add (K.mul (kap1 K inv ι Rb R' t1) X) K.zero = _
  unfold kap1
  rw [← hc4]
  generalize iv K inv (Rb + 1) = v
  generalize iv K inv (R' + 1) = w
  show K.add (K.mul (K.mul (K.add K.one K.one) (K.add
    (K.mul (K.mul (K.add K.one K.one) (K.mul ι ι))
      (K.mul (K.add (K.mul (castN K (cube R')) K.one) (K.mul (castN K 135) w)) (K.mul v v)))
    (K.mul (K.mul (K.add K.one K.one) (K.mul ι ι))
      (K.add (K.mul (castN K (cube R')) (K.mul (iv K inv (t1 + 1)) (iv K inv (t1 + 1))))
        (K.mul (castN K 135) w))))) X) K.zero = _
  generalize iv K inv (t1 + 1) = s
  generalize castN K (cube R') = q
  generalize castN K 135 = f
  lib_ring

end Gen
end KapChoose

#print axioms KapChoose.scaleY
#print axioms KapChoose.iv_le_one
#print axioms KapChoose.sq_le
#print axioms KapChoose.part
#print axioms KapChoose.kap_choose
