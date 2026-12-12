/-
  ns/StepUniform.lean — T37 cycle 1838 (goal G858a, piece 4a): the step-size comparison uniform in time, abstract
  form, over an ordered field. With x_n = Qe(a_n, b_{2n}) (2k-scheme against k-scheme), y_n = Qe(c_n(2), b_{2n+2})
  (two k-steps from a_n against two k-steps from b_{2n}) and z_n = Qe(a_{n+1}, c_n(2)) (the local defect):
      k·x_{n+1} ≤ k(1 + k)·y_n + (1 + k)·z_n      (StepCauchy.split_Qe)
      y_n ≤ G·x_n                                   (two contracting k-steps, DampContract.geo)
      z_n ≤ k·k·(k·C)                               (LocalDefect)
  and r = (1 + k)G with r + d = 1, c·d = 1 (r < 1: the contraction beats the split factor), then
    step_rec      x_{n+1} ≤ r·x_n + (1 + k)·k²·C
    step_uniform  x_n ≤ x_0 + (1 + k)·k²·C·c   for every n
  — O(k²)·(1/(1 − r)); since 1 − r is of order k (r ≈ 1 − θk), the step-size error is O(k) uniformly on the whole
  time axis, against gⁿ·n·k³ in StepCauchy.
  Lean 4 core plus ns/ContrRec, ns/EnstGlobal (le_of_mul_le).
-/
import ns.ContrRec
import ns.RatModel

namespace StepUniform
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge EnstGlobal

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)

theorem step_rec (k G C xn xn1 yn zn : R) (hk : O.nn k) (hk0 : k ≠ K.zero)
    (split : Le K O.toCone (K.mul k xn1) (K.add (K.mul (K.mul k (K.add K.one k)) yn) (K.mul (K.add K.one k) zn)))
    (hy : Le K O.toCone yn (K.mul G xn)) (hz : Le K O.toCone zn (K.mul (K.mul k k) (K.mul k C))) :
    Le K O.toCone xn1 (K.add (K.mul (K.mul (K.add K.one k) G) xn) (K.mul (K.add K.one k) (K.mul (K.mul k k) C))) := by
  have n1k : O.nn (K.add K.one k) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) hk
  have a := le_add' K O.toCone _ _ _ _ (le_mul_nn K O.toCone (K.mul k (K.add K.one k)) _ _ (O.nn_mul _ _ hk n1k) hy)
    (le_mul_nn K O.toCone (K.add K.one k) _ _ n1k hz)
  apply EnstGlobal.le_of_mul_le K O k _ _ hk hk0
  refine le_trans' K O.toCone _ _ _ split (le_trans' K O.toCone _ _ _ a ⟨K.zero, O.nn_zero, ?_⟩)
  lib_ring

theorem step_uniform (k G C d c : R) (x y z : Nat → R) (hk : O.nn k) (hk0 : k ≠ K.zero) (hG : O.nn G)
    (hC : O.nn C) (hd : O.nn d) (hc : O.nn c) (hx0 : O.nn (x 0))
    (hr : K.add (K.mul (K.add K.one k) G) d = K.one) (hcd : K.mul c d = K.one)
    (split : ∀ n, Le K O.toCone (K.mul k (x (n + 1)))
      (K.add (K.mul (K.mul k (K.add K.one k)) (y n)) (K.mul (K.add K.one k) (z n))))
    (hy : ∀ n, Le K O.toCone (y n) (K.mul G (x n))) (hz : ∀ n, Le K O.toCone (z n) (K.mul (K.mul k k) (K.mul k C))) :
    ∀ n, Le K O.toCone (x n) (K.add (x 0) (K.mul (K.mul (K.add K.one k) (K.mul (K.mul k k) C)) c)) := by
  have n1k : O.nn (K.add K.one k) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) hk
  exact ContrRec.contr_rec K O (K.mul (K.add K.one k) G) d c (K.mul (K.add K.one k) (K.mul (K.mul k k) C)) x
    (O.nn_mul _ _ n1k hG) hd hr hcd hx0 (O.nn_mul _ _ n1k (O.nn_mul _ _ (O.nn_sq k) hC)) hc
    (fun n => step_rec K O k G C (x n) (x (n + 1)) (y n) (z n) hk hk0 (split n) (hy n) (hz n))

end Gen
end StepUniform

#print axioms StepUniform.step_rec
#print axioms StepUniform.step_uniform
