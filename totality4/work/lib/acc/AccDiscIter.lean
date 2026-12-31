/-
  lib/acc/AccDiscIter.lean — T46 shared library, P vs NP cell 5' (round 1569, route F1 step 3b). Iterating the
  discrepancy step. Over any commutative ring with a positive cone: if 0 <= A i, 0 <= c i and A i ^2 <= c i * A (i+1)
  for every i, then
    A 0 ^ (2^k) <= C k * A k        with C 0 = 1, C (k+1) = C k * C k * c k        (disc_iter)
  where sqk x k is x squared k times (x^(2^k)). With disc_step (AccDiscStep) as the one-step inequality this is the
  k-fold BNS bound. Helpers: le_trans' and mul_le for the cone order.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccDiscStep
namespace LibAccDiscIter
set_option autoImplicit false
open DetChain LibRing LibCS

variable {R : Type} (K : CRing R)

/-- x squared k times: x^(2^k). -/
def sqk (x : R) : Nat → R
  | 0 => x
  | k + 1 => K.mul (sqk x k) (sqk x k)

/-- the constant of the k-fold bound. -/
def cC (c : Nat → R) : Nat → R
  | 0 => K.one
  | k + 1 => K.mul (K.mul (cC c k) (cC c k)) (c k)

theorem le_trans' (P : Pos K) (a b d : R) (h1 : P.nn (sub K b a)) (h2 : P.nn (sub K d b)) : P.nn (sub K d a) := by
  have e : sub K d a = K.add (sub K d b) (sub K b a) := by lib_ring
  rw [e]; exact P.nn_add _ _ h2 h1

theorem mul_le (P : Pos K) (x a b : R) (hx : P.nn x) (h : P.nn (sub K b a)) : P.nn (sub K (K.mul x b) (K.mul x a)) := by
  have e : sub K (K.mul x b) (K.mul x a) = K.mul x (sub K b a) := by lib_ring
  rw [e]; exact P.nn_mul _ _ hx h

theorem sqk_nn (P : Pos K) (x : R) (hx : P.nn x) : ∀ k, P.nn (sqk K x k)
  | 0 => hx
  | k + 1 => P.nn_mul _ _ (sqk_nn P x hx k) (sqk_nn P x hx k)

theorem cC_nn (P : Pos K) (c : Nat → R) (hc : ∀ i, P.nn (c i)) : ∀ k, P.nn (cC K c k)
  | 0 => by
    have e : K.one = K.mul K.one K.one := by lib_ring
    show P.nn K.one
    rw [e]; exact P.nn_sq _
  | k + 1 => P.nn_mul _ _ (P.nn_mul _ _ (cC_nn P c hc k) (cC_nn P c hc k)) (hc k)

/-- **disc_iter**: A 0 ^ (2^k) <= C k * A k. -/
theorem disc_iter (P : Pos K) (A c : Nat → R) (hA : ∀ i, P.nn (A i)) (hc : ∀ i, P.nn (c i))
    (hstep : ∀ i, P.nn (sub K (K.mul (c i) (A (i + 1))) (K.mul (A i) (A i)))) :
    ∀ k, P.nn (sub K (K.mul (cC K c k) (A k)) (sqk K (A 0) k))
  | 0 => by
    have e : sub K (K.mul (cC K c 0) (A 0)) (sqk K (A 0) 0) = K.zero := by
      show sub K (K.mul K.one (A 0)) (A 0) = K.zero
      lib_ring
    rw [e]; exact P.nn_zero
  | k + 1 => by
    have ih := disc_iter P A c hA hc hstep k
    have hCA : P.nn (K.mul (cC K c k) (A k)) := P.nn_mul _ _ (cC_nn K P c hc k) (hA k)
    have s1 := LibAccDiscStep.sq_mono K P (sqk K (A 0) k) (K.mul (cC K c k) (A k)) (sqk_nn K P (A 0) (hA 0) k) ih
    have s2 := mul_le K P (K.mul (cC K c k) (cC K c k)) (K.mul (A k) (A k)) (K.mul (c k) (A (k + 1)))
      (P.nn_mul _ _ (cC_nn K P c hc k) (cC_nn K P c hc k)) (hstep k)
    have e1 : K.mul (K.mul (cC K c k) (A k)) (K.mul (cC K c k) (A k))
        = K.mul (K.mul (cC K c k) (cC K c k)) (K.mul (A k) (A k)) := by lib_ring
    have e2 : K.mul (cC K c (k + 1)) (A (k + 1))
        = K.mul (K.mul (cC K c k) (cC K c k)) (K.mul (c k) (A (k + 1))) := by
      show K.mul (K.mul (K.mul (cC K c k) (cC K c k)) (c k)) (A (k + 1)) = _
      lib_ring
    rw [e1] at s1
    rw [e2]
    exact le_trans' K P _ _ _ s1 s2

end LibAccDiscIter

#print axioms LibAccDiscIter.le_trans'
#print axioms LibAccDiscIter.mul_le
#print axioms LibAccDiscIter.sqk_nn
#print axioms LibAccDiscIter.cC_nn
#print axioms LibAccDiscIter.disc_iter
