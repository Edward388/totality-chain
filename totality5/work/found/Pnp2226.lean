/-
  T330 piece 2226. found/Pnp2226 -- the multilinear extension over a commutative ring (gap reduction,
  window 5 side: the proof table and the clause values as polynomials, for window 4's line tests and
  sum-check).

  eqF K x b is x for b = true and one - x for b = false. mleR K m f xs, for f on bit strings of length m,
  splits on the first coordinate: eqF x false * (extension of f (false :: _)) + eqF x true * (extension
  of f (true :: _)); it is affine in every coordinate by construction. At a Boolean point it takes the
  value of f there (mle_bool): mleR K m f (map embB y0) = f y0 for |y0| = m. sumB K m g sums g over the
  Boolean cube in the same order (the sum the sum-check protocol checks); sumB of the extension of a
  table that is zero on the cube is zero (sumB_zero).
    * eqF, mleR, eq_one_f, eq_one_t, eq_zero_f, eq_zero_t, mle_bool, sumB, sumB_zero.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2225

namespace Found.Pnp2226

set_option autoImplicit false

open DetChain
open Found.Pnp2225 (embB neg_zero)

variable {R : Type} (K : CRing R)

/-- x for true, one - x for false. -/
def eqF (x : R) : Bool -> R
  | true => x
  | false => K.add K.one (K.neg x)

/-- The multilinear extension of f (bit strings of length m) at the point xs. -/
def mleR : Nat -> (List Bool -> R) -> List R -> R
  | 0, f, _ => f []
  | _ + 1, _, [] => K.zero
  | m + 1, f, x :: xs => K.add (K.mul (eqF K x false) (mleR m (fun y => f (false :: y)) xs))
      (K.mul (eqF K x true) (mleR m (fun y => f (true :: y)) xs))

theorem eq_one_f : eqF K K.one false = K.zero := K.add_neg K.one
theorem eq_one_t : eqF K K.one true = K.one := rfl
theorem eq_zero_f : eqF K K.zero false = K.one := by
  show K.add K.one (K.neg K.zero) = K.one
  rw [neg_zero K]
  exact add_zero' K K.one
theorem eq_zero_t : eqF K K.zero true = K.zero := rfl

theorem mle_bool : forall (m : Nat) (f : List Bool -> R) (y0 : List Bool), y0.length = m ->
    mleR K m f (y0.map (embB K)) = f y0
  | 0, f, [], _ => rfl
  | 0, _, _ :: _, h => Nat.noConfusion h
  | _ + 1, _, [], h => Nat.noConfusion h
  | m + 1, f, true :: y0, h => by
    show K.add (K.mul (eqF K K.one false) (mleR K m (fun y => f (false :: y)) (y0.map (embB K))))
      (K.mul (eqF K K.one true) (mleR K m (fun y => f (true :: y)) (y0.map (embB K)))) = f (true :: y0)
    rw [eq_one_f K, eq_one_t K, zero_mul' K, K.zero_add, K.one_mul]
    exact mle_bool m (fun y => f (true :: y)) y0 (Nat.succ.inj h)
  | m + 1, f, false :: y0, h => by
    show K.add (K.mul (eqF K K.zero false) (mleR K m (fun y => f (false :: y)) (y0.map (embB K))))
      (K.mul (eqF K K.zero true) (mleR K m (fun y => f (true :: y)) (y0.map (embB K)))) = f (false :: y0)
    rw [eq_zero_f K, eq_zero_t K, zero_mul' K, add_zero' K, K.one_mul]
    exact mle_bool m (fun y => f (false :: y)) y0 (Nat.succ.inj h)

/-- The sum of g over the Boolean cube of dimension m. -/
def sumB : Nat -> (List R -> R) -> R
  | 0, g => g []
  | m + 1, g => K.add (sumB m (fun xs => g (K.zero :: xs))) (sumB m (fun xs => g (K.one :: xs)))

theorem sumB_zero : forall (m : Nat) (g : List R -> R), (forall y : List Bool, y.length = m -> g (y.map (embB K)) = K.zero) ->
    sumB K m g = K.zero
  | 0, g, h => h [] rfl
  | m + 1, g, h => by
    show K.add (sumB K m (fun xs => g (K.zero :: xs))) (sumB K m (fun xs => g (K.one :: xs))) = K.zero
    rw [sumB_zero m (fun xs => g (K.zero :: xs)) (fun y hy => h (false :: y) (congrArg Nat.succ hy)),
      sumB_zero m (fun xs => g (K.one :: xs)) (fun y hy => h (true :: y) (congrArg Nat.succ hy)), K.zero_add]

end Found.Pnp2226

#print axioms Found.Pnp2226.eqF
#print axioms Found.Pnp2226.mleR
#print axioms Found.Pnp2226.eq_one_f
#print axioms Found.Pnp2226.eq_one_t
#print axioms Found.Pnp2226.eq_zero_f
#print axioms Found.Pnp2226.eq_zero_t
#print axioms Found.Pnp2226.mle_bool
#print axioms Found.Pnp2226.sumB
#print axioms Found.Pnp2226.sumB_zero
