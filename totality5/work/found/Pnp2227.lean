/-
  T330 piece 2227. found/Pnp2227 -- the weighted cube sum is the multilinear extension at the weight
  point (gap reduction, window 5 side: all clause conditions of the tableau become one sum).

  eqT K b x = b x + (1 - b)(1 - x) and eqL K beta xs is its product over the coordinates. At x = 0 and
  x = 1 the factor is 1 - b and b (eqT_zero, eqT_one). sumB is linear in a constant factor (sumB_mul) and
  respects pointwise equality (sumB_congr). So the weighted cube sum sum_x eqL beta x * W x equals the
  multilinear extension of the Boolean table of W at beta (sum_eq_mle). If W vanishes on the Boolean cube,
  the weighted sum is zero for every beta (sum_zero, completeness). The other direction (a table nonzero
  somewhere has a nonzero extension, which vanishes at few beta) is the Schwartz-Zippel part.
    * eqT, eqL, eqT_zero, eqT_one, sumB_congr, sumB_mul, sum_eq_mle, sum_zero.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2226

namespace Found.Pnp2227

set_option autoImplicit false

open DetChain
open Found.Pnp2225 (embB neg_zero)
open Found.Pnp2226 (mleR sumB eqF)

variable {R : Type} (K : CRing R)

def eqT (b x : R) : R := K.add (K.mul b x) (K.mul (K.add K.one (K.neg b)) (K.add K.one (K.neg x)))

def eqL : List R -> List R -> R
  | [], [] => K.one
  | [], _ :: _ => K.one
  | _ :: _, [] => K.one
  | b :: beta, x :: xs => K.mul (eqT K b x) (eqL beta xs)

theorem eqT_zero (b : R) : eqT K b K.zero = K.add K.one (K.neg b) := by
  unfold eqT
  rw [mul_zero K, K.zero_add, neg_zero K, add_zero' K, K.mul_comm, K.one_mul]

theorem eqT_one (b : R) : eqT K b K.one = b := by
  unfold eqT
  rw [K.add_neg K.one, mul_zero K, add_zero' K, K.mul_comm, K.one_mul]

theorem sumB_congr : forall (m : Nat) (g g' : List R -> R), (forall xs, g xs = g' xs) -> sumB K m g = sumB K m g'
  | 0, _, _, h => h []
  | m + 1, g, g', h => by
    show K.add (sumB K m (fun xs => g (K.zero :: xs))) (sumB K m (fun xs => g (K.one :: xs))) =
      K.add (sumB K m (fun xs => g' (K.zero :: xs))) (sumB K m (fun xs => g' (K.one :: xs)))
    rw [sumB_congr m (fun xs => g (K.zero :: xs)) (fun xs => g' (K.zero :: xs)) (fun xs => h _),
      sumB_congr m (fun xs => g (K.one :: xs)) (fun xs => g' (K.one :: xs)) (fun xs => h _)]

theorem sumB_mul (c : R) : forall (m : Nat) (g : List R -> R), sumB K m (fun xs => K.mul c (g xs)) = K.mul c (sumB K m g)
  | 0, _ => rfl
  | m + 1, g => by
    show K.add (sumB K m (fun xs => K.mul c (g (K.zero :: xs)))) (sumB K m (fun xs => K.mul c (g (K.one :: xs)))) =
      K.mul c (K.add (sumB K m (fun xs => g (K.zero :: xs))) (sumB K m (fun xs => g (K.one :: xs))))
    rw [sumB_mul c m (fun xs => g (K.zero :: xs)), sumB_mul c m (fun xs => g (K.one :: xs)), K.distrib]

theorem sum_eq_mle : forall (m : Nat) (beta : List R) (W : List R -> R), beta.length = m ->
    sumB K m (fun xs => K.mul (eqL K beta xs) (W xs)) = mleR K m (fun y => W (y.map (embB K))) beta
  | 0, [], W, _ => K.one_mul (W [])
  | 0, _ :: _, _, h => Nat.noConfusion h
  | _ + 1, [], _, h => Nat.noConfusion h
  | m + 1, b :: beta, W, h => by
    have hl : beta.length = m := Nat.succ.inj h
    show K.add (sumB K m (fun xs => K.mul (K.mul (eqT K b K.zero) (eqL K beta xs)) (W (K.zero :: xs))))
        (sumB K m (fun xs => K.mul (K.mul (eqT K b K.one) (eqL K beta xs)) (W (K.one :: xs)))) =
      K.add (K.mul (eqF K b false) (mleR K m (fun y => W (K.zero :: y.map (embB K))) beta))
        (K.mul (eqF K b true) (mleR K m (fun y => W (K.one :: y.map (embB K))) beta))
    have e0 := sumB_congr K m (fun xs => K.mul (K.mul (eqT K b K.zero) (eqL K beta xs)) (W (K.zero :: xs)))
      (fun xs => K.mul (K.add K.one (K.neg b)) (K.mul (eqL K beta xs) (W (K.zero :: xs))))
      (fun xs => by rw [eqT_zero K, K.mul_assoc])
    have e1 := sumB_congr K m (fun xs => K.mul (K.mul (eqT K b K.one) (eqL K beta xs)) (W (K.one :: xs)))
      (fun xs => K.mul b (K.mul (eqL K beta xs) (W (K.one :: xs))))
      (fun xs => by rw [eqT_one K, K.mul_assoc])
    rw [e0, e1, sumB_mul K (K.add K.one (K.neg b)) m (fun xs => K.mul (eqL K beta xs) (W (K.zero :: xs))),
      sumB_mul K b m (fun xs => K.mul (eqL K beta xs) (W (K.one :: xs))),
      sum_eq_mle m beta (fun xs => W (K.zero :: xs)) hl,
      sum_eq_mle m beta (fun xs => W (K.one :: xs)) hl]
    rfl

/-- Completeness: a W vanishing on the Boolean cube has weighted cube sum zero at every beta. -/
theorem sum_zero (m : Nat) (beta : List R) (W : List R -> R)
    (hW : forall y : List Bool, y.length = m -> W (y.map (embB K)) = K.zero) :
    sumB K m (fun xs => K.mul (eqL K beta xs) (W xs)) = K.zero :=
  Found.Pnp2226.sumB_zero K m _ (fun y hy => by
    show K.mul (eqL K beta (y.map (embB K))) (W (y.map (embB K))) = K.zero
    rw [hW y hy, mul_zero K])

end Found.Pnp2227

#print axioms Found.Pnp2227.eqT
#print axioms Found.Pnp2227.eqL
#print axioms Found.Pnp2227.eqT_zero
#print axioms Found.Pnp2227.eqT_one
#print axioms Found.Pnp2227.sumB_congr
#print axioms Found.Pnp2227.sumB_mul
#print axioms Found.Pnp2227.sum_eq_mle
#print axioms Found.Pnp2227.sum_zero
