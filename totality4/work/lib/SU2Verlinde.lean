/-
  lib/SU2Verlinde.lean — T46 shared library: global dimension, simple current and the Fibonacci table of the
  level-k SU(2) fusion ring, for chi_n = chi_n(t, 1) over any commutative ring.
    chi_double      chi_(2m+2) = chi_(m+1)^2 − chi_m^2
    chi_double_step chi_(2m+4) − chi_(2m+2) = (t^2 − 4) chi_(m+1)^2 + 2
    sqS, sq_sum     (4 − t^2) Σ_(n ≤ N) chi_n^2 + chi_(2N+2) = 2N + 3          (no level relation)
    global_dim      chi_(k+1) = 0  ->  (4 − t^2) Σ_(n ≤ k) chi_n^2 = 2(k + 2)
    simple_current  chi_(k+1) = 0, i + n = k  ->  chi_k chi_n = chi_i
    fib_22, fib_33, fib_32, fib_31   level 3 (chi_4 = 0): chi_2^2 = 1 + chi_2, chi_3^2 = 1, chi_3 chi_2 = chi_1, chi_3 chi_1 = chi_2
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SU2Level

namespace LibSU2Verlinde
open DetChain LibRing LibSU2Char LibSU2Level

variable {R : Type} (K : CRing R) (t : R)

/-- **chi_(2m+2) = chi_(m+1)^2 − chi_m^2.** -/
theorem chi_double (m : Nat) :
    chi K t K.one (2 * m + 2) = K.add (K.mul (chi K t K.one (m + 1)) (chi K t K.one (m + 1))) (K.neg (K.mul (chi K t K.one m) (chi K t K.one m))) := by
  have a := (cg_char K t K.one (m + 1)).1 0
  have b := (cg_char K t K.one m).1 0
  rw [cgS_succ] at a
  rw [show m + 1 + 0 = m + 1 from rfl] at a
  rw [show m + 0 = m from rfl] at b
  rw [a, b, show 0 + 2 * m + 2 = 2 * m + 2 by lib_nat]
  generalize chi K t K.one (2 * m + 2) = x; generalize cgS K t K.one m 0 = y; lib_ring

/-- **chi_(2m+4) − chi_(2m+2) = (t^2 − 4) chi_(m+1)^2 + 2.** -/
theorem chi_double_step (m : Nat) :
    K.add (chi K t K.one (2 * m + 4)) (K.neg (chi K t K.one (2 * m + 2)))
      = K.add (K.mul (K.add (K.mul t t) (K.neg (castN K 4))) (K.mul (chi K t K.one (m + 1)) (chi K t K.one (m + 1)))) (castN K 2) := by
  rw [show 2 * m + 4 = 2 * (m + 1) + 2 by lib_nat, chi_double, chi_double]
  have c := LibSU2Cassini.cassini K t K.one m
  rw [pw_one, rec1] at c
  rw [show m + 1 + 1 = m + 2 from rfl, rec1]
  show _ = K.add (K.mul (K.add (K.mul t t) (K.neg (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero)))))) _)
    (K.add K.one (K.add K.one K.zero))
  generalize chi K t K.one (m + 1) = a at c ⊢; generalize chi K t K.one m = b at c ⊢
  have e : K.add (K.add (K.mul (K.add (K.mul t a) (K.neg b)) (K.add (K.mul t a) (K.neg b))) (K.neg (K.mul a a)))
        (K.neg (K.add (K.mul a a) (K.neg (K.mul b b))))
      = K.add (K.add (K.mul (K.add (K.mul t t) (K.neg (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero)))))) (K.mul a a))
          (K.add K.one (K.add K.one K.zero)))
        (K.mul (K.add K.one K.one) (K.add (K.add (K.mul a a) (K.neg (K.mul b (K.add (K.mul t a) (K.neg b))))) (K.neg K.one))) := by
    lib_ring
  rw [e, c]; lib_ring

/-- Σ_(n ≤ N) chi_n^2. -/
def sqS : Nat → R
  | 0 => K.mul (chi K t K.one 0) (chi K t K.one 0)
  | N + 1 => K.add (sqS N) (K.mul (chi K t K.one (N + 1)) (chi K t K.one (N + 1)))

/-- **(4 − t^2) Σ_(n ≤ N) chi_n^2 + chi_(2N+2) = 2N + 3.** -/
theorem sq_sum : ∀ N, K.add (K.mul (K.add (castN K 4) (K.neg (K.mul t t))) (sqS K t N)) (chi K t K.one (2 * N + 2)) = castN K (2 * N + 3)
  | 0 => by
    show K.add (K.mul (K.add (castN K 4) (K.neg (K.mul t t))) (K.mul K.one K.one)) (chi K t K.one (0 + 2)) = castN K 3
    rw [rec1, chi_one]
    show K.add (K.mul (K.add (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero)))) (K.neg (K.mul t t))) (K.mul K.one K.one))
      (K.add (K.mul t t) (K.neg K.one)) = K.add K.one (K.add K.one (K.add K.one K.zero))
    lib_ring
  | N + 1 => by
    have ih := sq_sum N
    have st := chi_double_step K t N
    rw [show 2 * (N + 1) + 2 = 2 * N + 4 by lib_nat, show 2 * (N + 1) + 3 = (2 * N + 3) + 1 + 1 by lib_nat]
    show K.add (K.mul (K.add (castN K 4) (K.neg (K.mul t t))) (K.add (sqS K t N) (K.mul (chi K t K.one (N + 1)) (chi K t K.one (N + 1)))))
      (chi K t K.one (2 * N + 4)) = K.add K.one (K.add K.one (castN K (2 * N + 3)))
    rw [← ih]
    have e4 : chi K t K.one (2 * N + 4)
        = K.add (K.add (chi K t K.one (2 * N + 4)) (K.neg (chi K t K.one (2 * N + 2)))) (chi K t K.one (2 * N + 2)) := by
      generalize chi K t K.one (2 * N + 4) = x; generalize chi K t K.one (2 * N + 2) = y; lib_ring
    rw [e4, st]
    show K.add (K.mul (K.add (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero)))) (K.neg (K.mul t t)))
        (K.add (sqS K t N) (K.mul (chi K t K.one (N + 1)) (chi K t K.one (N + 1)))))
      (K.add (K.add (K.mul (K.add (K.mul t t) (K.neg (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero))))))
        (K.mul (chi K t K.one (N + 1)) (chi K t K.one (N + 1)))) (K.add K.one (K.add K.one K.zero))) (chi K t K.one (2 * N + 2)))
      = K.add K.one (K.add K.one (K.add (K.mul (K.add (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero)))) (K.neg (K.mul t t))) (sqS K t N))
        (chi K t K.one (2 * N + 2))))
    generalize sqS K t N = S; generalize chi K t K.one (N + 1) = a; generalize chi K t K.one (2 * N + 2) = c
    lib_ring

/-- **Global dimension at level k: (4 − t^2) Σ_(n ≤ k) chi_n^2 = 2(k + 2).** -/
theorem global_dim (k : Nat) (hz : chi K t K.one (k + 1) = K.zero) :
    K.mul (K.add (castN K 4) (K.neg (K.mul t t))) (sqS K t k) = castN K (2 * (k + 2)) := by
  have s := sq_sum K t k
  have a := level_anti K t k hz k
  have q := level_sq K t k hz
  rw [show 2 * k + 2 = k + k + 2 by lib_nat, a, q] at s
  rw [show 2 * (k + 2) = (2 * k + 3) + 1 by lib_nat]
  show _ = K.add K.one (castN K (2 * k + 3))
  rw [← s]
  show _ = K.add K.one (K.add (K.mul (K.add (castN K 4) (K.neg (K.mul t t))) (sqS K t k)) (K.neg K.one))
  generalize K.mul (K.add (castN K 4) (K.neg (K.mul t t))) (sqS K t k) = x; lib_ring

/-- **Simple current: chi_k chi_n = chi_i when i + n = k (level k).** -/
theorem simple_current (k : Nat) (hz : chi K t K.one (k + 1) = K.zero) (i : Nat) : ∀ n, i + n = k →
    K.mul (chi K t K.one k) (chi K t K.one n) = chi K t K.one i
  | 0, h => by
    have e : i = k := h
    rw [e, chi_zero]; generalize chi K t K.one k = a; lib_ring
  | s + 1, h => by
    have f := level_fusion K t k hz 0 s i (by rw [← h]; lib_nat)
    rw [show 0 + s + 1 = s + 1 by lib_nat, show s + 1 + i = k by rw [← h]; lib_nat] at f
    have c : K.mul (chi K t K.one k) (chi K t K.one (s + 1)) = K.mul (chi K t K.one (s + 1)) (chi K t K.one k) := by
      generalize chi K t K.one k = a; generalize chi K t K.one (s + 1) = b; lib_ring
    rw [c, f]; rfl

/-- Fibonacci fusion (level 3): chi_2^2 = 1 + chi_2. -/
theorem fib_22 (hz : chi K t K.one 4 = K.zero) : K.mul (chi K t K.one 2) (chi K t K.one 2) = K.add K.one (chi K t K.one 2) := by
  have c := (cg_char K t K.one 2).1 0
  rw [c, cgS_succ, cgS_succ]
  show K.add (K.add (chi K t K.one 0) (chi K t K.one 2)) (chi K t K.one 4) = _
  rw [hz, chi_zero]; generalize chi K t K.one 2 = a; lib_ring

/-- Fibonacci fusion (level 3): chi_3^2 = 1. -/
theorem fib_33 (hz : chi K t K.one 4 = K.zero) : K.mul (chi K t K.one 3) (chi K t K.one 3) = K.one :=
  level_sq K t 3 hz

/-- Fibonacci fusion (level 3): chi_3 chi_2 = chi_1. -/
theorem fib_32 (hz : chi K t K.one 4 = K.zero) : K.mul (chi K t K.one 3) (chi K t K.one 2) = chi K t K.one 1 :=
  simple_current K t 3 hz 1 2 rfl

/-- Fibonacci fusion (level 3): chi_3 chi_1 = chi_2. -/
theorem fib_31 (hz : chi K t K.one 4 = K.zero) : K.mul (chi K t K.one 3) (chi K t K.one 1) = chi K t K.one 2 :=
  simple_current K t 3 hz 2 1 rfl

end LibSU2Verlinde

#print axioms LibSU2Verlinde.chi_double
#print axioms LibSU2Verlinde.chi_double_step
#print axioms LibSU2Verlinde.sq_sum
#print axioms LibSU2Verlinde.global_dim
#print axioms LibSU2Verlinde.simple_current
#print axioms LibSU2Verlinde.fib_22
#print axioms LibSU2Verlinde.fib_33
#print axioms LibSU2Verlinde.fib_32
#print axioms LibSU2Verlinde.fib_31
