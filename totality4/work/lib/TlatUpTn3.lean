/-
  lib/TlatUpTn3.lean — T46 shared library, third part of U_p T_n = T_n U_p: counting tools for sums over the pairs
  pairL (box N) (rng P).
    bool_eq        two Bools that imply each other are equal
    onehot_pairs   a relation that, on the pairs with b < P, is "(y, b) = (y0, b0)" sums to 1
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatUpTn2
import lib.Jacobsthal
import lib.Binom

namespace LibTlatUpTn3
open DetChain LibRing LibSum LibSemi LibLegSum LibHeckeBox

theorem bool_eq (a b : Bool) (h1 : a = true → b = true) (h2 : b = true → a = true) : a = b := by
  cases a with
  | false => cases b with
    | false => rfl
    | true => exact Bool.noConfusion (h2 rfl)
  | true => cases b with
    | false => exact Bool.noConfusion (h1 rfl)
    | true => rfl

section
variable {R : Type} (K : CSemi R)

/-- **One-hot over pairs.** -/
theorem onehot_pairs (N P u v w b0 : Nat) (hu : u < N) (hv : v < N) (hw : w < N) (hb : b0 < P)
    (r : (Nat × Nat × Nat) × Nat → Bool)
    (hr : ∀ y b, b < P → r (y, b) = (decide (y = (u, v, w)) && decide (b = b0))) :
    sum K (fun s => indK K (r s)) (pairL (box N) (rng P)) = K.one := by
  rw [sum_pairL]
  have inner : ∀ y, sum K (fun b => indK K (r (y, b))) (rng P) = indK K (decide (y = (u, v, w))) := fun y => by
    rw [sum_ext_mem K _ (fun b => K.mul (indK K (decide (y = (u, v, w)))) (indK K (decide (b = b0)))) (rng P)
      (fun b hb' => by rw [hr y b (LibBinom.mem_rng hb'), LibJac.indK_and])]
    rw [← mul_sum K, onehot_rng K b0 P hb, K.mul_comm, K.one_mul]
  rw [sum_ext K _ _ inner]
  exact onehot_box K N u v w hu hv hw
end

end LibTlatUpTn3

#print axioms LibTlatUpTn3.bool_eq
#print axioms LibTlatUpTn3.onehot_pairs
