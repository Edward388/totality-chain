/-
  lang/GenCubic — T43, cycle 186: F[∛c] over any base field F: the cubic ring K[t]/(t³ − c) and its Frobenius.

  Port of CubicFrob to an arbitrary commutative ring K (the base field 𝔽_q):
    nsm_cubic, char_cubic, scal_mul, pw_embed3, tt, tmul, t_cube, t_pow, t_pow1, decomp
    frob3G     q = p^N = 3m + 1, a^q = a on K:  (a + bt + dt²)^q = a + ωbt + ω²dt², ω = c^m       (FrobIter)

  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.Cubic
import lang.FrobIter
import lang.FinPow2

namespace GenCubic

open FTAChain Frobenius

abbrev R3 {S : Type} (K : DetChain.CRing S) (c : S) := Cubic.cubic K c

variable {S : Type} (K : DetChain.CRing S) (c : S)

theorem nsm_cubic (x : S × S × S) : ∀ k,
    nsm (R3 K c) k x = (nsm K k x.1, nsm K k x.2.1, nsm K k x.2.2)
  | 0 => rfl
  | k + 1 => by
    show (R3 K c).add (nsm (R3 K c) k x) x = _
    rw [nsm_cubic x k]; rfl

theorem char_cubic (P : Nat) (hc : nsm K P K.one = K.zero) : nsm (R3 K c) P (R3 K c).one = (R3 K c).zero := by
  show nsm (R3 K c) P (K.one, K.zero, K.zero) = (K.zero, K.zero, K.zero)
  rw [nsm_cubic]
  show (nsm K P K.one, nsm K P K.zero, nsm K P K.zero) = _
  rw [hc, FinPow2.nsm_zeroG]

theorem scal_mul (s : S) (x : S × S × S) :
    (R3 K c).mul (s, K.zero, K.zero) x = (K.mul s x.1, K.mul s x.2.1, K.mul s x.2.2) := by
  apply Prod.ext
  · show K.add (K.mul s x.1) (K.mul c (K.add (K.mul K.zero x.2.2) (K.mul K.zero x.2.1))) = K.mul s x.1; lib_ring
  · apply Prod.ext
    · show K.add (K.add (K.mul s x.2.1) (K.mul K.zero x.1)) (K.mul c (K.mul K.zero x.2.2)) = K.mul s x.2.1; lib_ring
    · show K.add (K.add (K.mul s x.2.2) (K.mul K.zero x.2.1)) (K.mul K.zero x.1) = K.mul s x.2.2; lib_ring

theorem pw_embed3 (a : S) : ∀ k, pw (R3 K c) (a, K.zero, K.zero) k = (pw K a k, K.zero, K.zero)
  | 0 => rfl
  | k + 1 => by
    show (R3 K c).mul (pw (R3 K c) (a, K.zero, K.zero) k) (a, K.zero, K.zero) = _
    rw [pw_embed3 a k, scal_mul]
    show ((K.mul (pw K a k) a), K.mul (pw K a k) K.zero, K.mul (pw K a k) K.zero) = _
    rw [DetChain.mul_zero]; rfl

def tt : S × S × S := (K.zero, K.one, K.zero)

theorem tmul (x : S × S × S) :
    (R3 K c).mul (tt K) x = (K.mul c x.2.2, x.1, x.2.1) := by
  apply Prod.ext
  · show K.add (K.mul K.zero x.1) (K.mul c (K.add (K.mul K.one x.2.2) (K.mul K.zero x.2.1))) = K.mul c x.2.2; lib_ring
  · apply Prod.ext
    · show K.add (K.add (K.mul K.zero x.2.1) (K.mul K.one x.1)) (K.mul c (K.mul K.zero x.2.2)) = x.1; lib_ring
    · show K.add (K.add (K.mul K.zero x.2.2) (K.mul K.one x.2.1)) (K.mul K.zero x.1) = x.2.1; lib_ring

theorem pw_t_succ (k : Nat) : pw (R3 K c) (tt K) (k + 1) = (R3 K c).mul (tt K) (pw (R3 K c) (tt K) k) := (R3 K c).mul_comm _ _

theorem t_cube : pw (R3 K c) (tt K) 3 = (c, K.zero, K.zero) := by
  rw [pw_t_succ, pw_t_succ, pw_t_succ, show pw (R3 K c) (tt K) 0 = (K.one, K.zero, K.zero) from rfl, tmul, tmul, tmul]
  apply Prod.ext
  · show K.mul c K.one = c; rw [K.mul_comm, K.one_mul]
  · apply Prod.ext
    · show K.mul c K.zero = K.zero; exact DetChain.mul_zero K c
    · show K.mul c K.zero = K.zero; exact DetChain.mul_zero K c


theorem t_pow (m : Nat) : Frobenius.pw (R3 K c) (tt K) (3 * m) = (Frobenius.pw K c m, K.zero, K.zero) := by
  rw [← TwoPower.pwpow, t_cube, pw_embed3]

theorem t_pow1 (m : Nat) : Frobenius.pw (R3 K c) (tt K) (3 * m + 1) = (K.zero, Frobenius.pw K c m, K.zero) := by
  rw [pw_t_succ, t_pow, tmul]
  apply Prod.ext
  · show K.mul c K.zero = K.zero; exact DetChain.mul_zero K c
  · rfl

/-- x = a + b t + d t². -/
theorem decomp (x : S × S × S) :
    x = (R3 K c).add (x.1, K.zero, K.zero) ((R3 K c).add ((R3 K c).mul (x.2.1, K.zero, K.zero) (tt K))
      ((R3 K c).mul (x.2.2, K.zero, K.zero) ((R3 K c).mul (tt K) (tt K)))) := by
  apply Prod.ext
  · show x.1 = K.add (x.1) (K.add (K.add (K.mul (x.2.1) (K.zero)) (K.mul c (K.add (K.mul (K.zero) (K.zero)) (K.mul (K.zero) (K.one))))) (K.add (K.mul (x.2.2) (K.add (K.mul (K.zero) (K.zero)) (K.mul c (K.add (K.mul (K.one) (K.zero)) (K.mul (K.zero) (K.one)))))) (K.mul c (K.add (K.mul (K.zero) (K.add (K.add (K.mul (K.zero) (K.zero)) (K.mul (K.one) (K.one))) (K.mul (K.zero) (K.zero)))) (K.mul (K.zero) (K.add (K.add (K.mul (K.zero) (K.one)) (K.mul (K.one) (K.zero))) (K.mul c (K.mul (K.zero) (K.zero))))))))); lib_ring
  · apply Prod.ext
    · show x.2.1 = K.add (K.zero) (K.add (K.add (K.add (K.mul (x.2.1) (K.one)) (K.mul (K.zero) (K.zero))) (K.mul c (K.mul (K.zero) (K.zero)))) (K.add (K.add (K.mul (x.2.2) (K.add (K.add (K.mul (K.zero) (K.one)) (K.mul (K.one) (K.zero))) (K.mul c (K.mul (K.zero) (K.zero))))) (K.mul (K.zero) (K.add (K.mul (K.zero) (K.zero)) (K.mul c (K.add (K.mul (K.one) (K.zero)) (K.mul (K.zero) (K.one))))))) (K.mul c (K.mul (K.zero) (K.add (K.add (K.mul (K.zero) (K.zero)) (K.mul (K.one) (K.one))) (K.mul (K.zero) (K.zero))))))); lib_ring
    · show x.2.2 = K.add (K.zero) (K.add (K.add (K.add (K.mul (x.2.1) (K.zero)) (K.mul (K.zero) (K.one))) (K.mul (K.zero) (K.zero))) (K.add (K.add (K.mul (x.2.2) (K.add (K.add (K.mul (K.zero) (K.zero)) (K.mul (K.one) (K.one))) (K.mul (K.zero) (K.zero)))) (K.mul (K.zero) (K.add (K.add (K.mul (K.zero) (K.one)) (K.mul (K.one) (K.zero))) (K.mul c (K.mul (K.zero) (K.zero)))))) (K.mul (K.zero) (K.add (K.mul (K.zero) (K.zero)) (K.mul c (K.add (K.mul (K.one) (K.zero)) (K.mul (K.zero) (K.one)))))))); lib_ring

/-- **Frobenius over any base: (a + bt + dt²)^q = a + ωbt + ω²dt², ω = c^m, q = p^N = 3m + 1, a^q = a on K.** -/
theorem frob3G (j : Nat) (hpr : ∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (hch : nsm K (j + 1 + 1) K.one = K.zero)
    (N m : Nat) (hq : FrobIter.npow (j + 1 + 1) N = 3 * m + 1) (hf : ∀ a : S, Frobenius.pw K a (FrobIter.npow (j + 1 + 1) N) = a)
    (x : S × S × S) :
    Frobenius.pw (R3 K c) x (FrobIter.npow (j + 1 + 1) N) = (x.1, K.mul (Frobenius.pw K c m) x.2.1, K.mul (K.mul (Frobenius.pw K c m) (Frobenius.pw K c m)) x.2.2) := by
  have hc := char_cubic K c (j + 1 + 1) hch
  conv => lhs; rw [decomp K c x]
  rw [FrobIter.frob_iter_add (R3 K c) j hpr hc, FrobIter.frob_iter_add (R3 K c) j hpr hc, Frobenius.pw_mul, Frobenius.pw_mul, Frobenius.pw_mul,
    pw_embed3, pw_embed3, pw_embed3, hf, hf, hf, hq, t_pow1]
  apply Prod.ext
  · show K.add (x.1) (K.add (K.add (K.mul (x.2.1) (K.zero)) (K.mul c (K.add (K.mul (K.zero) (K.zero)) (K.mul (K.zero) ((Frobenius.pw K c m)))))) (K.add (K.mul (x.2.2) (K.add (K.mul (K.zero) (K.zero)) (K.mul c (K.add (K.mul ((Frobenius.pw K c m)) (K.zero)) (K.mul (K.zero) ((Frobenius.pw K c m))))))) (K.mul c (K.add (K.mul (K.zero) (K.add (K.add (K.mul (K.zero) (K.zero)) (K.mul ((Frobenius.pw K c m)) ((Frobenius.pw K c m)))) (K.mul (K.zero) (K.zero)))) (K.mul (K.zero) (K.add (K.add (K.mul (K.zero) ((Frobenius.pw K c m))) (K.mul ((Frobenius.pw K c m)) (K.zero))) (K.mul c (K.mul (K.zero) (K.zero))))))))) = x.1; lib_ring
  · apply Prod.ext
    · show K.add (K.zero) (K.add (K.add (K.add (K.mul (x.2.1) ((Frobenius.pw K c m))) (K.mul (K.zero) (K.zero))) (K.mul c (K.mul (K.zero) (K.zero)))) (K.add (K.add (K.mul (x.2.2) (K.add (K.add (K.mul (K.zero) ((Frobenius.pw K c m))) (K.mul ((Frobenius.pw K c m)) (K.zero))) (K.mul c (K.mul (K.zero) (K.zero))))) (K.mul (K.zero) (K.add (K.mul (K.zero) (K.zero)) (K.mul c (K.add (K.mul ((Frobenius.pw K c m)) (K.zero)) (K.mul (K.zero) ((Frobenius.pw K c m)))))))) (K.mul c (K.mul (K.zero) (K.add (K.add (K.mul (K.zero) (K.zero)) (K.mul ((Frobenius.pw K c m)) ((Frobenius.pw K c m)))) (K.mul (K.zero) (K.zero))))))) = K.mul (Frobenius.pw K c m) x.2.1; lib_ring
    · show K.add (K.zero) (K.add (K.add (K.add (K.mul (x.2.1) (K.zero)) (K.mul (K.zero) ((Frobenius.pw K c m)))) (K.mul (K.zero) (K.zero))) (K.add (K.add (K.mul (x.2.2) (K.add (K.add (K.mul (K.zero) (K.zero)) (K.mul ((Frobenius.pw K c m)) ((Frobenius.pw K c m)))) (K.mul (K.zero) (K.zero)))) (K.mul (K.zero) (K.add (K.add (K.mul (K.zero) ((Frobenius.pw K c m))) (K.mul ((Frobenius.pw K c m)) (K.zero))) (K.mul c (K.mul (K.zero) (K.zero)))))) (K.mul (K.zero) (K.add (K.mul (K.zero) (K.zero)) (K.mul c (K.add (K.mul ((Frobenius.pw K c m)) (K.zero)) (K.mul (K.zero) ((Frobenius.pw K c m))))))))) = K.mul (K.mul (Frobenius.pw K c m) (Frobenius.pw K c m)) x.2.2; lib_ring

end GenCubic

#print axioms GenCubic.nsm_cubic
#print axioms GenCubic.char_cubic
#print axioms GenCubic.scal_mul
#print axioms GenCubic.pw_embed3
#print axioms GenCubic.tt
#print axioms GenCubic.tmul
#print axioms GenCubic.pw_t_succ
#print axioms GenCubic.t_cube
#print axioms GenCubic.t_pow
#print axioms GenCubic.t_pow1
#print axioms GenCubic.decomp
#print axioms GenCubic.frob3G
