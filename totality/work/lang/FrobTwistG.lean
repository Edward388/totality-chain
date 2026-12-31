/-
  lang/FrobTwistG — LGL Shimura step E9 (any genus: the quadratic twist). The quadratic twist has Frobenius roots
  −α_1, …, −α_k, so with lang/FrobZetaG:
      Σ (−α_i)^(2n) = Σ α_i^(2n),   Σ (−α_i)^(2n+1) = −Σ α_i^(2n+1)                             (ps_even, ps_odd)
      N'_(2n) = N_(2n),   N'_(2n+1) + N_(2n+1) = 2 (1 + q^(2n+1))                                (tw_even, tw_odd)
  generalising lang/FrobTwist2 (genus 2, n = 0) to every genus and every n.
    neg_sq, pw_neg_even, pw_neg_odd, ps_even, ps_odd, tw_even, tw_odd and the ring identities z0–z3
  Lean 4 core plus lang/FrobBaseG; proofs by hand (lib_ring), no axioms.
-/
import lang.FrobBaseG

namespace FrobTwistG

open DetChain LibRing FrobZetaG FrobBaseG

section
variable {R : Type} (K : CRing R)

theorem neg_sq (a : R) : FrobPow4.pw K (K.neg a) 2 = FrobPow4.pw K a 2 := by
  show K.mul (K.mul K.one (K.neg a)) (K.neg a) = K.mul (K.mul K.one a) a
  lib_ring

theorem pw_neg_even (a : R) (n : Nat) : FrobPow4.pw K (K.neg a) (2 * n) = FrobPow4.pw K a (2 * n) := by
  rw [← pw_mul K (K.neg a) 2 n, neg_sq K a, pw_mul K a 2 n]

theorem z1 (x a : R) : K.mul x (K.neg a) = K.neg (K.mul x a) := by lib_ring

theorem pw_neg_odd (a : R) (n : Nat) : FrobPow4.pw K (K.neg a) (2 * n + 1) = K.neg (FrobPow4.pw K a (2 * n + 1)) := by
  show K.mul (FrobPow4.pw K (K.neg a) (2 * n)) (K.neg a) = K.neg (K.mul (FrobPow4.pw K a (2 * n)) a)
  rw [pw_neg_even K a n]
  exact z1 K _ a

theorem ps_even (n : Nat) : ∀ as : List R, psL K (as.map K.neg) (2 * n) = psL K as (2 * n)
  | [] => rfl
  | a :: t => by
    show K.add (FrobPow4.pw K (K.neg a) (2 * n)) (psL K (t.map K.neg) (2 * n)) = K.add (FrobPow4.pw K a (2 * n)) (psL K t (2 * n))
    rw [pw_neg_even K a n, ps_even n t]

theorem z2 (x y : R) : K.add (K.neg x) (K.neg y) = K.neg (K.add x y) := by lib_ring
theorem z0 : K.zero = K.neg (K.zero : R) := by lib_ring

theorem ps_odd (n : Nat) : ∀ as : List R, psL K (as.map K.neg) (2 * n + 1) = K.neg (psL K as (2 * n + 1))
  | [] => z0 K
  | a :: t => by
    show K.add (FrobPow4.pw K (K.neg a) (2 * n + 1)) (psL K (t.map K.neg) (2 * n + 1))
      = K.neg (K.add (FrobPow4.pw K a (2 * n + 1)) (psL K t (2 * n + 1)))
    rw [pw_neg_odd K a n, ps_odd n t]
    exact z2 K _ _

/-- **N'_(2n) = N_(2n).** -/
theorem tw_even (q : R) (as : List R) (n : Nat) : nL K q (as.map K.neg) (2 * n) = nL K q as (2 * n) := by
  show K.add (K.add (FrobPow4.pw K K.one (2 * n)) (FrobPow4.pw K q (2 * n))) (K.neg (psL K (as.map K.neg) (2 * n)))
    = K.add (K.add (FrobPow4.pw K K.one (2 * n)) (FrobPow4.pw K q (2 * n))) (K.neg (psL K as (2 * n)))
  rw [ps_even K n as]

theorem z3 (o p s : R) : K.add (K.add (K.add o p) (K.neg (K.neg s))) (K.add (K.add o p) (K.neg s))
    = K.add (K.add o p) (K.add o p) := by lib_ring

/-- **N'_(2n+1) + N_(2n+1) = 2 (1 + q^(2n+1)).** -/
theorem tw_odd (q : R) (as : List R) (n : Nat) :
    K.add (nL K q (as.map K.neg) (2 * n + 1)) (nL K q as (2 * n + 1))
    = K.add (K.add (K.one) (FrobPow4.pw K q (2 * n + 1))) (K.add K.one (FrobPow4.pw K q (2 * n + 1))) := by
  show K.add (K.add (K.add (FrobPow4.pw K K.one (2 * n + 1)) (FrobPow4.pw K q (2 * n + 1))) (K.neg (psL K (as.map K.neg) (2 * n + 1))))
      (K.add (K.add (FrobPow4.pw K K.one (2 * n + 1)) (FrobPow4.pw K q (2 * n + 1))) (K.neg (psL K as (2 * n + 1)))) = _
  rw [ps_odd K n as, one_pw K (2 * n + 1)]
  exact z3 K _ _ _

end

end FrobTwistG

#print axioms FrobTwistG.neg_sq
#print axioms FrobTwistG.pw_neg_even
#print axioms FrobTwistG.z1
#print axioms FrobTwistG.pw_neg_odd
#print axioms FrobTwistG.ps_even
#print axioms FrobTwistG.z2
#print axioms FrobTwistG.z0
#print axioms FrobTwistG.ps_odd
#print axioms FrobTwistG.tw_even
#print axioms FrobTwistG.z3
#print axioms FrobTwistG.tw_odd
