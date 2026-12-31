/-
  lib/TwistProd.lean — T46 shared library: the sign-twisted Euler product.

    pw_add2     x^(a+b) = x^a x^b
    pw_sq       (x²)^n = x^(n+n)
    twist_odd   (1 − (−x)^(2k+1))(1 − x^(2k+1)) = 1 − (x²)^(2k+1)
    twist_fin   (−x;−x)_{2T} · (x;x)_{2T} · (x⁴;x⁴)_T = (x²;x²)_T² · (x²;x²)_{2T}        (any commutative ring)
  Infinite form: (−x;−x)(x;x)(x⁴;x⁴) = (x²;x²)³, so q(−q⁴;−q⁴)²(q⁸;q⁸)² = η(8τ)⁸/(η(4τ)²η(16τ)²) (64a = 32a twisted).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EtaQuot

namespace LibTwistProd
open DetChain LibRing LibQBinom LibJTPFinite LibQPoch LibEtaQuot

variable {R : Type} (K : CRing R)

theorem pw_add2 (x : R) (a : Nat) : ∀ b, pw K x (a + b) = K.mul (pw K x a) (pw K x b)
  | 0 => by show pw K x a = K.mul (pw K x a) K.one; lib_ring
  | b + 1 => by
    show K.mul (pw K x (a + b)) x = K.mul (pw K x a) (K.mul (pw K x b) x)
    rw [pw_add2 x a b]; lib_ring

theorem pw_sq (x : R) : ∀ n, pw K (pw K x 2) n = pw K x (n + n)
  | 0 => rfl
  | n + 1 => by
    show K.mul (pw K (pw K x 2) n) (pw K x 2) = pw K x (n + 1 + (n + 1))
    rw [pw_sq x n, show n + 1 + (n + 1) = (n + n) + 2 from Nat.succ_add n (n + 1) ▸ rfl, pw_add2 K x (n + n) 2]

theorem neg_sq (x : R) : pw K (K.neg x) 2 = pw K x 2 := by
  show K.mul (K.mul K.one (K.neg x)) (K.neg x) = K.mul (K.mul K.one x) x; lib_ring

theorem twist_odd (x : R) (j : Nat) :
    K.mul (sub K K.one (pw K (K.neg x) (j + j + 1))) (sub K K.one (pw K x (j + j + 1)))
      = sub K K.one (pw K (pw K x 2) (j + j + 1)) := by
  have e1 : pw K (K.neg x) (j + j + 1) = K.mul (pw K (pw K x 2) j) (K.neg x) := by
    show K.mul (pw K (K.neg x) (j + j)) (K.neg x) = _
    rw [← pw_sq K (K.neg x) j, neg_sq]
  have e2 : pw K x (j + j + 1) = K.mul (pw K (pw K x 2) j) x := by
    show K.mul (pw K x (j + j)) x = _
    rw [← pw_sq K x j]
  have e3 : pw K (pw K x 2) (j + j + 1) = K.mul (pw K (pw K x 2) (j + j)) (pw K x 2) := rfl
  have e4 : pw K (pw K x 2) (j + j) = K.mul (pw K (pw K x 2) j) (pw K (pw K x 2) j) := pw_add2 K _ j j
  rw [e1, e2, e3, e4]
  show _ = sub K K.one (K.mul (K.mul (pw K (pw K x 2) j) (pw K (pw K x 2) j)) (K.mul (K.mul K.one x) x))
  lib_ring

/-- **(−x;−x)_{2T}(x;x)_{2T}(x⁴;x⁴)_T = (x²;x²)_T²(x²;x²)_{2T}.** -/
theorem twist_fin (x : R) (T : Nat) :
    K.mul (K.mul (qp K (K.neg x) (T + T)) (qp K x (T + T))) (qp K (pw K x 4) T)
      = K.mul (K.mul (qp K (pw K x 2) T) (qp K (pw K x 2) T)) (qp K (pw K x 2) (T + T)) := by
  have h4 : pw K x 4 = pw K (pw K x 2) 2 := (pw_sq K x 2).symm
  have hodd : K.mul (oddP K (K.neg x) T) (oddP K x T) = oddP K (pw K x 2) T := by
    unfold oddP
    rw [← prodF_mul K]
    exact prodF_ext K _ _ (fun j => twist_odd K x j) T
  rw [even_split K (K.neg x) T, even_split K x T, even_split K (pw K x 2) T, neg_sq, h4, ← hodd]
  lib_ring

end LibTwistProd

#print axioms LibTwistProd.pw_sq
#print axioms LibTwistProd.twist_odd
#print axioms LibTwistProd.twist_fin

#print axioms LibTwistProd.pw_add2
#print axioms LibTwistProd.neg_sq
