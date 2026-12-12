/-
  lib/HeckeRelLevel.lean — T46 shared library (G1473, agent1 T51): the Hecke relation with bad primes (level N).

    eig_all_level    good primes: T_q-eigen with factor c(q); bad primes: U_q-eigen and c(q) = 0
                     ⇒ every prime q: hk q (c q) a n = a(q)·a(n)  (a_1 = 1)
    hecke_rel_level  c completely multiplicative, c 1 = 1, c(q) = 0 at bad primes (e.g. c(d) = χ(d)d^(k−1),
                     χ a Dirichlet character mod N), a normalized as above ⇒ for 0 < m, n:
                       a(m)·a(n) = Σ_{d ∣ gcd(m,n)} c(d)·a((m/d)·(n/d))
    bad_pow          bad prime q: a(q^e)·a(q^t) = a(q^(e+t))
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HeckeRel
import lib.HeckeLevel

namespace LibHeckeRelLevel
open DetChain LibRing LibMod LibSum LibHeckeOp LibHeckeLin LibPrimePow

variable {R : Type} (K : CRing R)

theorem eig_all_level (bad : Nat → Bool) (c a : Nat → R)
    (hgood : ∀ q, Prime q → bad q = false → ∀ n, hk K q (c q) a n = K.mul (a q) (a n))
    (hbad : ∀ q, Prime q → bad q = true → ∀ n, up q a n = K.mul (a q) (a n))
    (hcz : ∀ q, Prime q → bad q = true → c q = K.zero) :
    ∀ q, Prime q → ∀ n, hk K q (c q) a n = K.mul (a q) (a n) := by
  intro q hq n
  cases hb : bad q
  · exact hgood q hq hb n
  · rw [hcz q hq hb]
    exact LibHeckeLevel.up_to_hk K q (a q) a (hbad q hq hb) n

theorem hecke_rel_level (bad : Nat → Bool) (c a : Nat → R)
    (hgood : ∀ q, Prime q → bad q = false → ∀ n, hk K q (c q) a n = K.mul (a q) (a n))
    (hbad : ∀ q, Prime q → bad q = true → ∀ n, up q a n = K.mul (a q) (a n))
    (hcz : ∀ q, Prime q → bad q = true → c q = K.zero)
    (h1 : a 1 = K.one) (hc1 : c 1 = K.one) (hcm : ∀ x y, c (x * y) = K.mul (c x) (c y))
    {m n : Nat} (hm : 0 < m) (hn : 0 < n) :
    K.mul (a m) (a n) = LibSum.sum (toSemi K) (fun d => K.mul (c d) (a (LibDivSum.cof m d * LibDivSum.cof n d)))
      (LibDivs.divs (LibFastGcd.fgcd m n)) :=
  LibHeckeRel.hecke_rel K c a (eig_all_level K bad c a hgood hbad hcz) h1 hc1 hcm hm hn

theorem up_pow_mul {q : Nat} (a : Nat → R) (h1 : a 1 = K.one) (h : ∀ n, up q a n = K.mul (a q) (a n)) (x : Nat) :
    ∀ e, a (q ^ e * x) = K.mul (a (q ^ e)) (a x)
  | 0 => by
    show a (1 * x) = K.mul (a 1) (a x)
    rw [Nat.one_mul, h1]
    generalize a x = X
    lib_ring
  | e + 1 => by
    have r1 : a (q ^ (e + 1) * x) = K.mul (a q) (a (q ^ e * x)) := by
      have := h (q ^ e * x)
      show a (q ^ e * q * x) = _
      rw [show q ^ e * q * x = q * (q ^ e * x) by lib_nat]
      exact this
    have r2 : a (q ^ (e + 1)) = K.mul (a q) (a (q ^ e)) := by
      have := h (q ^ e)
      show a (q ^ e * q) = _
      rw [show q ^ e * q = q * q ^ e by lib_nat]
      exact this
    rw [r1, r2, up_pow_mul a h1 h x e]
    generalize a q = A
    generalize a (q ^ e) = B
    generalize a x = X
    lib_ring

theorem bad_pow {q : Nat} (a : Nat → R) (h1 : a 1 = K.one) (h : ∀ n, up q a n = K.mul (a q) (a n)) (e t : Nat) :
    K.mul (a (q ^ e)) (a (q ^ t)) = a (q ^ (e + t)) := by
  rw [LibHeckeRelPP.pow_add', up_pow_mul K a h1 h (q ^ t) e]

end LibHeckeRelLevel

#print axioms LibHeckeRelLevel.eig_all_level
#print axioms LibHeckeRelLevel.hecke_rel_level
#print axioms LibHeckeRelLevel.up_pow_mul
#print axioms LibHeckeRelLevel.bad_pow
