/-
  bsd/LocalCoef.lean — BSD goal BB-1p (the local coefficients of L(E32, s) and of its Hecke character agree): with
  Gaussian integers as pairs of integers,
    sk u v n      the coefficient of T^n in 1/((1 - uT)(1 - vT)), sum_{i <= n} u^i v^(n-i) (s_{n+1} = v s_n + u^(n+1))
    sk_rec        s_{n+2} = (u + v) s_{n+1} - (u v) s_n
    ck a p n      the coefficients of the Euler factor of E at p: c_0 = 1, c_1 = a, c_{n+2} = a c_{n+1} - p c_n
    sk_real       if u + v = a and u v = p (real), then s_n = c_n for every n
    split_local   at a prime p = 1 mod 4 with primary pi, pi conj(pi) = p: the local series of psi at the two primes
                  above p has the coefficients of the Euler factor of E32 at p
    dk q n        the coefficients of 1/(1 - q T^2) (the local series of psi at an inert prime, q = psi(p) = -p)
    inert_local   at a prime p = 3 mod 4: the coefficients of the Euler factor of E32 at p are those of 1/(1 + p T^2)
  Lean 4 core plus bsd/EulerTwo. Proofs by hand.
-/
import bsd.EulerTwo

namespace LocalCoef
open Open.BSDF DetChain LibRing LibSum LibSemi LibMod LibZp LibEulerCrit LibLeg LibLegSum LibSqrt CntFold CntZN BB1Stmt LibInt EulerMatch

/-- Negation of a Gaussian integer. -/
def gneg (u : Int × Int) : Int × Int := (-u.1, -u.2)

/-- Powers u^n. -/
def gpow (u : Int × Int) : Nat → Int × Int
  | 0 => (1, 0)
  | n + 1 => gmul u (gpow u n)

/-- **The coefficient of T^n in 1/((1 - uT)(1 - vT)).** -/
def sk (u v : Int × Int) : Nat → Int × Int
  | 0 => (1, 0)
  | n + 1 => gadd (gmul v (sk u v n)) (gpow u (n + 1))

/-- **The coefficients of the Euler factor 1/(1 - aT + pT^2).** -/
def ck (a p : Int) : Nat → Int
  | 0 => 1
  | 1 => a
  | n + 2 => a * ck a p (n + 1) - p * ck a p n

/-- **The coefficients of 1/(1 - q T^2).** -/
def dk (q : Int) : Nat → Int
  | 0 => 1
  | 1 => 0
  | n + 2 => q * dk q n

/-- **s_{n+2} = (u + v) s_{n+1} - (u v) s_n.** -/
theorem sk_rec (u v : Int × Int) (n : Nat) :
    sk u v (n + 2) = gadd (gmul (gadd u v) (sk u v (n + 1))) (gneg (gmul (gmul u v) (sk u v n))) := by
  show gadd (gmul v (gadd (gmul v (sk u v n)) (gpow u (n + 1)))) (gmul u (gpow u (n + 1)))
    = gadd (gmul (gadd u v) (gadd (gmul v (sk u v n)) (gpow u (n + 1)))) (gneg (gmul (gmul u v) (sk u v n)))
  generalize sk u v n = S
  generalize gpow u (n + 1) = P
  obtain ⟨u1, u2⟩ := u
  obtain ⟨v1, v2⟩ := v
  obtain ⟨s1, s2⟩ := S
  obtain ⟨p1, p2⟩ := P
  show (((v1 * ((v1 * s1 - v2 * s2) + p1) - v2 * ((v1 * s2 + v2 * s1) + p2)) + (u1 * p1 - u2 * p2)), ((v1 * ((v1 * s2 + v2 * s1) + p2) + v2 * ((v1 * s1 - v2 * s2) + p1)) + (u1 * p2 + u2 * p1))) = ((((u1 + v1) * ((v1 * s1 - v2 * s2) + p1) - (u2 + v2) * ((v1 * s2 + v2 * s1) + p2)) + (-((u1 * v1 - u2 * v2) * s1 - (u1 * v2 + u2 * v1) * s2))), (((u1 + v1) * ((v1 * s2 + v2 * s1) + p2) + (u2 + v2) * ((v1 * s1 - v2 * s2) + p1)) + (-((u1 * v1 - u2 * v2) * s2 + (u1 * v2 + u2 * v1) * s1))))
  rw [show ((v1 * ((v1 * s1 - v2 * s2) + p1) - v2 * ((v1 * s2 + v2 * s1) + p2)) + (u1 * p1 - u2 * p2)) = (((u1 + v1) * ((v1 * s1 - v2 * s2) + p1) - (u2 + v2) * ((v1 * s2 + v2 * s1) + p2)) + (-((u1 * v1 - u2 * v2) * s1 - (u1 * v2 + u2 * v1) * s2))) by lib_int, show ((v1 * ((v1 * s2 + v2 * s1) + p2) + v2 * ((v1 * s1 - v2 * s2) + p1)) + (u1 * p2 + u2 * p1)) = (((u1 + v1) * ((v1 * s2 + v2 * s1) + p2) + (u2 + v2) * ((v1 * s1 - v2 * s2) + p1)) + (-((u1 * v1 - u2 * v2) * s2 + (u1 * v2 + u2 * v1) * s1))) by lib_int]

/-- s_1 = u + v. -/
theorem sk_one (u v : Int × Int) : sk u v 1 = gadd u v := by
  show gadd (gmul v (1, 0)) (gmul u (1, 0)) = gadd u v
  obtain ⟨u1, u2⟩ := u
  obtain ⟨v1, v2⟩ := v
  show (((v1 * 1 - v2 * 0) + (u1 * 1 - u2 * 0)), ((v1 * 0 + v2 * 1) + (u1 * 0 + u2 * 1))) = (u1 + v1, u2 + v2)
  rw [show ((v1 * 1 - v2 * 0) + (u1 * 1 - u2 * 0)) = u1 + v1 by lib_int, show ((v1 * 0 + v2 * 1) + (u1 * 0 + u2 * 1)) = u2 + v2 by lib_int]

/-- The real step. -/
theorem real_step (a p c1 c0 : Int) :
    gadd (gmul (a, 0) (c1, 0)) (gneg (gmul (p, 0) (c0, 0))) = (a * c1 - p * c0, 0) := by
  show (a * c1 - 0 * 0 + -(p * c0 - 0 * 0), a * 0 + 0 * c1 + -(p * 0 + 0 * c0)) = (a * c1 - p * c0, 0)
  rw [show a * c1 - 0 * 0 + -(p * c0 - 0 * 0) = a * c1 - p * c0 by lib_int,
    show a * 0 + 0 * c1 + -(p * 0 + 0 * c0) = 0 by lib_int]

/-- **If u + v = a and u v = p, then s_n = c_n for every n.** -/
theorem sk_real (u v : Int × Int) (a p : Int) (ht : gadd u v = (a, 0)) (hn : gmul u v = (p, 0)) :
    ∀ n, sk u v n = (ck a p n, 0) ∧ sk u v (n + 1) = (ck a p (n + 1), 0)
  | 0 => ⟨rfl, by rw [sk_one, ht]; rfl⟩
  | n + 1 => by
    have ih := sk_real u v a p ht hn n
    refine ⟨ih.2, ?_⟩
    show sk u v (n + 2) = (ck a p (n + 2), 0)
    rw [sk_rec, ih.1, ih.2, ht, hn, real_step]
    rfl

/-- **Split primes: the local series of psi has the coefficients of the Euler factor of E32.** -/
theorem split_local (m : Nat) (hp : Prime1 (k m)) (j : Nat) (hm : m + 1 = 2 * j) :
    ∃ pi : Int × Int, Primary pi ∧
      ∀ n, sk pi (gconj pi) n = (ck (ap e32 (k m + 1)) (Int.ofNat (k m + 1)) n, 0) := by
  obtain ⟨pi, hpr, hn, ht⟩ := split_factor m hp j hm
  exact ⟨pi, hpr, fun n => (sk_real pi (gconj pi) _ _ ht hn n).1⟩

/-- c_n(0, p) = d_n(-p). -/
theorem ck_zero (p : Int) : ∀ n, ck 0 p n = dk (-p) n ∧ ck 0 p (n + 1) = dk (-p) (n + 1)
  | 0 => ⟨rfl, rfl⟩
  | n + 1 => by
    have ih := ck_zero p n
    refine ⟨ih.2, ?_⟩
    show 0 * ck 0 p (n + 1) - p * ck 0 p n = -p * dk (-p) n
    rw [ih.1]
    lib_int

/-- **Inert primes: the Euler factor of E32 at p has the coefficients of 1/(1 + p T^2) = 1/(1 - psi(p) T^2).** -/
theorem inert_local (p : Nat) (hp : Prime p) (h4 : p % 4 = 3) :
    ∀ n, ck (ap e32 p) (Int.ofNat p) n = dk (-(Int.ofNat p)) n := by
  have h := inert_factor p hp h4
  intro n
  rw [h.2.1]
  exact (ck_zero (Int.ofNat p) n).1

end LocalCoef

#print axioms LocalCoef.gneg
#print axioms LocalCoef.gpow
#print axioms LocalCoef.sk
#print axioms LocalCoef.ck
#print axioms LocalCoef.dk
#print axioms LocalCoef.sk_rec
#print axioms LocalCoef.sk_one
#print axioms LocalCoef.real_step
#print axioms LocalCoef.sk_real
#print axioms LocalCoef.split_local
#print axioms LocalCoef.ck_zero
#print axioms LocalCoef.inert_local
