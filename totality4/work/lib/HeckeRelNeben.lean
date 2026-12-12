/-
  lib/HeckeRelNeben.lean — T46 shared library (G1481, agent1 T51): the Hecke relation at level N with character χ.

    neben_rel   χ completely multiplicative, χ(1) = 1, χ(q) = 0 at the bad primes (q ∣ N);
                good primes: T_q-eigen with factor χ(q)q^k; bad primes: U_q-eigen; a_1 = 1
                ⇒ for 0 < m, n:  a(m)·a(n) = Σ_{d ∣ gcd(m,n)} χ(d)d^k·a((m/d)·(n/d))     (k = weight − 1)
  From HeckeRelLevel.hecke_rel_level with c = HeckeRelTwist.cw χ k.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HeckeRelLevel
import lib.HeckeRelTwist

namespace LibHeckeRelNeben
open DetChain LibRing LibMod LibSum LibHeckeOp LibHeckeLin LibPrimePow LibHeckeRelTwist

variable {R : Type} (K : CRing R)

theorem cw_bad (χ : Nat → R) (k q : Nat) (h : χ q = K.zero) : cw K χ k q = K.zero := by
  unfold cw
  rw [h]
  generalize pw K (castN K q) k = X
  lib_ring

theorem neben_rel (bad : Nat → Bool) (χ a : Nat → R) (k : Nat)
    (hgood : ∀ q, Prime q → bad q = false → ∀ n, hk K q (cw K χ k q) a n = K.mul (a q) (a n))
    (hbad : ∀ q, Prime q → bad q = true → ∀ n, up q a n = K.mul (a q) (a n))
    (hχz : ∀ q, Prime q → bad q = true → χ q = K.zero)
    (h1 : a 1 = K.one) (hχ1 : χ 1 = K.one) (hχ : ∀ x y, χ (x * y) = K.mul (χ x) (χ y))
    {m n : Nat} (hm : 0 < m) (hn : 0 < n) :
    K.mul (a m) (a n) = sum (toSemi K) (fun d => K.mul (cw K χ k d) (a (LibDivSum.cof m d * LibDivSum.cof n d)))
      (LibDivs.divs (LibFastGcd.fgcd m n)) :=
  LibHeckeRelLevel.hecke_rel_level K bad (cw K χ k) a hgood hbad
    (fun q hq hb => cw_bad K χ k q (hχz q hq hb)) h1 (cw_one K χ hχ1 k) (cw_mul K χ hχ k) hm hn

end LibHeckeRelNeben

#print axioms LibHeckeRelNeben.cw_bad
#print axioms LibHeckeRelNeben.neben_rel
