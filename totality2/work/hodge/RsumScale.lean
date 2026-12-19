/-
  hodge/RsumScale.lean — HC-T3d-12 (the scale factors of two grids): for k, m > 0 and P = (1/(k m))^d,
      P m^d = (1/k)^d    and    P >= 0,
  the hypotheses hr and hP of hodge/RsumGrid.rsum_close. By qN (k m) = qN k qN m, 1/(a b) = (1/a)(1/b)
  (hodge/HomInv.inv_mul), (a b)^d = a^d b^d and m^d (1/m)^d = 1.
    castN_mul, qN_cast, qN_mul, pow_mul, pow_one, cast_pow, pow_nn
    scale_id, scale_nn          the statements
  Lean 4 core plus hodge/RsumGrid, hodge/HomInv, ns/CNParam. Proofs by hand.
-/
import hodge.RsumGrid
import hodge.HomInv
import ns.CNParam

namespace RsumScale
open Open.HodgeF LibRat Open.RQ LibRing

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem castN_mul (a : Nat) : ∀ b, castN ratR (a * b) = M (castN ratR a) (castN ratR b)
  | 0 => by show ratR.zero = M (castN ratR a) ratR.zero; lib_ring
  | b + 1 => by
    show castN ratR (a * b + a) = M (castN ratR a) (A ratR.one (castN ratR b))
    rw [RatModel.cast_add, castN_mul a b]
    lib_ring

theorem qN_cast (k : Nat) : qN k = castN ratR k := (RatArch.cast_q k).symm

theorem qN_mul (k m : Nat) : qN (k * m) = M (qN k) (qN m) := by
  rw [qN_cast, qN_cast, qN_cast, castN_mul]

theorem pow_mul (a b : Q) : ∀ d, powQ (M a b) d = M (powQ a d) (powQ b d)
  | 0 => by show ratR.one = M ratR.one ratR.one; lib_ring
  | d + 1 => by
    show M (powQ (M a b) d) (M a b) = M (M (powQ a d) a) (M (powQ b d) b)
    rw [pow_mul a b d]
    generalize powQ a d = x
    generalize powQ b d = y
    lib_ring

theorem pow_one : ∀ d, powQ ratR.one d = ratR.one
  | 0 => rfl
  | d + 1 => by
    show M (powQ ratR.one d) ratR.one = ratR.one
    rw [pow_one d]
    lib_ring

theorem cast_pow (m : Nat) : ∀ d, castN ratR (m ^ d) = powQ (castN ratR m) d
  | 0 => by show A ratR.one ratR.zero = ratR.one; lib_ring
  | d + 1 => by
    show castN ratR (m ^ d * m) = M (powQ (castN ratR m) d) (castN ratR m)
    rw [castN_mul, cast_pow m d]

theorem pow_nn (a : Q) (ha : ratPos.nn a) : ∀ d, ratPos.nn (powQ a d)
  | 0 => RatModel.nn_one' ratR RatModel.ratCone
  | d + 1 => ratPos.nn_mul _ _ (pow_nn a ha d) ha

/-- **P m^d = (1/k)^d.** -/
theorem scale_id (k m d : Nat) (hk : 0 < k) (hm : 0 < m) :
    M (powQ (invQ (qN (k * m))) d) (castN ratR (m ^ d)) = powQ (invQ (qN k)) d := by
  have hk0 : qN k ≠ zeroQ := by
    cases k with
    | zero => exact absurd hk (Nat.lt_irrefl 0)
    | succ k' => rw [qN_cast]; exact CNParam.cast_ne k'
  have hm0 : qN m ≠ zeroQ := by
    cases m with
    | zero => exact absurd hm (Nat.lt_irrefl 0)
    | succ m' => rw [qN_cast]; exact CNParam.cast_ne m'
  have hinv : M (invQ (qN m)) (qN m) = ratR.one := by
    have t : M (qN m) (invQ (qN m)) = ratR.one := mul_invQ (qN m) hm0
    rw [← t]
    lib_ring
  rw [qN_mul, HomInv.inv_mul (qN k) (qN m) hk0, pow_mul, cast_pow, ← qN_cast m]
  generalize powQ (invQ (qN k)) d = Pk
  have e : M (M Pk (powQ (invQ (qN m)) d)) (powQ (qN m) d) = M Pk (powQ (M (invQ (qN m)) (qN m)) d) := by
    rw [pow_mul]
    generalize powQ (invQ (qN m)) d = u
    generalize powQ (qN m) d = v
    lib_ring
  rw [e, hinv, pow_one]
  lib_ring

/-- **P >= 0.** -/
theorem scale_nn (k m d : Nat) (hk : 0 < k) (hm : 0 < m) : ratPos.nn (powQ (invQ (qN (k * m))) d) := by
  cases k with
  | zero => exact absurd hk (Nat.lt_irrefl 0)
  | succ k' =>
    cases m with
    | zero => exact absurd hm (Nat.lt_irrefl 0)
    | succ m' =>
      apply pow_nn
      rw [qN_cast]
      exact CNParam.iv_nn ((k' + 1) * m' + k')

end RsumScale

#print axioms RsumScale.castN_mul
#print axioms RsumScale.qN_cast
#print axioms RsumScale.qN_mul
#print axioms RsumScale.pow_mul
#print axioms RsumScale.pow_one
#print axioms RsumScale.cast_pow
#print axioms RsumScale.pow_nn
#print axioms RsumScale.scale_id
#print axioms RsumScale.scale_nn
