/-
  lib/AQPow.lean — T46 shared library (G2458, for agent1 T48 (CM coefficients at inert prime powers)):
  for an inert prime q (d ∤ q), with Q = q²:
    a_qpow_even   a(Q^j n) = a(Q)^j a(n)
    a_qpow_odd    q ∤ n ⇒ a(Q^j q n) = 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AQn
import lib.ARec
import lib.AZero

namespace LibAQPow
open LibInt LibGcd LibNormPiA LibPowCover LibSignTable LibASum LibFactorStrict LibInertA LibAQn LibARec LibAZero

theorem one_mul' (K : Int) (a : Int × Int) : mul K (1, 0) a = a := by
  rw [mul_comm]; exact mul_one K a

theorem mul_zero' (K : Int) : ∀ a : Int × Int, mul K a (0, 0) = (0, 0)
  | (a1, a2) => by
    show ((LibPiDvd.mulA K a1 a2 0 0, LibPiDvd.mulB K a1 a2 0 0) : Int × Int) = (0, 0)
    unfold LibPiDvd.mulA LibPiDvd.mulB; exact pair_eq (by lib_int) (by lib_int)

/-- **a(q^{2j} n) = a(q²)^j a(n).** -/
theorem a_qpow_even (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int))
    (q : Nat) (h1 : 1 < q) (hI : Inert ((k + 2 : Nat) : Int) q) (hqd : ¬ IDv ((e + 1 : Nat) : Int) (q : Int)) :
    ∀ j n, aS k e (pN (q * q) j * n) = mul ((k + 2 : Nat) : Int) (pw ((k + 2 : Nat) : Int) (aS k e (q * q)) j) (aS k e n)
  | 0, n => by
    rw [show pN (q * q) 0 * n = n from Nat.one_mul n]
    exact (one_mul' _ _).symm
  | j + 1, n => by
    rw [show pN (q * q) (j + 1) * n = q * q * (pN (q * q) j * n) by show q * q * pN (q * q) j * n = _; lib_nat,
      a_qqn k e h1d hp hn hpm hK q h1 hI hqd, a_qpow_even k e h1d hp hn hpm hK q h1 hI hqd j n, mul_assoc]
    rfl

/-- **a(q^{2j+1} n) = 0 for q ∤ n.** -/
theorem a_qpow_odd (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int))
    (q : Nat) (h1 : 1 < q) (hI : Inert ((k + 2 : Nat) : Int) q) (hqd : ¬ IDv ((e + 1 : Nat) : Int) (q : Int))
    (j n : Nat) (hqn : ¬ q ∣ n) : aS k e (pN (q * q) j * (q * n)) = (0, 0) := by
  rw [a_qpow_even k e h1d hp hn hpm hK q h1 hI hqd j (q * n), a_inert_once k e q n h1 hI hqn, mul_zero']

end LibAQPow

#print axioms LibAQPow.a_qpow_even
#print axioms LibAQPow.a_qpow_odd

#print axioms LibAQPow.one_mul'
#print axioms LibAQPow.mul_zero'
