/-
  lib/HeckeSigmaK.lean — T46 shared library (G1480, agent1 T51): the Hecke relation for σ_k (every k).

    pw_swap      (x^j)^k = (x^k)^j
    sigk_pp      σ_k(p^e) = Σ_{j ≤ e} (p^k)^j
    idk_one, idk_mul   d ↦ d^k is completely multiplicative with value 1 at 1
    sigk_eig     σ_k is an eigenvector of every T_p with factor c(p) = p^k and eigenvalue σ_k(p) = 1 + p^k
    sigk_rel     for 0 < m, n:  σ_k(m)·σ_k(n) = Σ_{d ∣ gcd(m,n)} d^k·σ_k((m/d)·(n/d))
  (any commutative ring; the Hecke relation of the Eisenstein series of weight k + 1).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HeckeSigmaRel
import lib.HeckeRelTwist
import lib.LucasFrob

namespace LibHeckeSigmaK
open DetChain LibRing LibSum LibDivs LibDivSum LibFastGcd LibCRTList LibHeckeOp LibPrimePow

variable {R : Type} (K : CRing R)

theorem pw_swap (x : R) (j k : Nat) : pw K (pw K x j) k = pw K (pw K x k) j := by
  rw [← LibLucasFrob.pw_mul' K x j k, ← LibLucasFrob.pw_mul' K x k j, Nat.mul_comm]

theorem sigk_pp {p : Nat} (hp : Prime p) (k e : Nat) :
    LibDivFun.sig K k (p ^ e) = LibHeckeSigma.gs K (pw K (castN K p) k) e := by
  rw [LibDivFun.sig_pp K hp k e]
  exact LibNewton.cv_ext K e _ _ _ _ (fun j => by
    show pw K (castN K (p ^ j)) k = pw K (pw K (castN K p) k) j
    rw [LibHeckeSigma.castN_pow, pw_swap]) (fun _ => rfl)

theorem idk_one (k : Nat) : LibDivFun.idk K k 1 = K.one := by
  show pw K (castN K 1) k = K.one
  rw [show castN K 1 = K.one by show K.add K.one K.zero = K.one; lib_ring, LibHeckeRelTwist.pw_one]

theorem idk_mul (k x y : Nat) : LibDivFun.idk K k (x * y) = K.mul (LibDivFun.idk K k x) (LibDivFun.idk K k y) := by
  show pw K (castN K (x * y)) k = K.mul (pw K (castN K x) k) (pw K (castN K y) k)
  rw [LibFrob.castN_mul K, LibHeckeRelTwist.pw_mul2]

theorem sigk_one (k : Nat) : LibDivFun.sig K k 1 = K.one := by
  rw [LibDivFun.sig_eq, show divs 1 = [1] by decide]
  show K.add (LibDivFun.idk K k 1) K.zero = K.one
  rw [idk_one]
  lib_ring

theorem sigk_zero (k : Nat) : LibDivFun.sig K k 0 = K.zero := by
  rw [LibDivFun.sig_eq]; rfl

theorem sigk_mul_prime (k : Nat) {m n : Nat} (hm : 0 < m) (h : ∀ q, Prime q → q ∣ m → ¬ q ∣ n) :
    LibDivFun.sig K k (m * n) = K.mul (LibDivFun.sig K k m) (LibDivFun.sig K k n) := by
  cases n with
  | zero =>
    have e := LibHeckeSigmaRel.one_of_primes hm h
    subst e
    rw [sigk_one]
    generalize LibDivFun.sig K k (1 * 0) = x
    show x = K.mul K.one x
    lib_ring
  | succ n' =>
    exact LibDivFun.sig_mult K k m (n' + 1) hm (Nat.zero_lt_succ n') (LibHeckeSigmaRel.cop_of_primes hm (Nat.zero_lt_succ n') h)

theorem sigk_eig (k : Nat) : ∀ p, Prime p → ∀ n, hk K p (LibDivFun.idk K k p) (LibDivFun.sig K k) n
    = K.mul (LibDivFun.sig K k p) (LibDivFun.sig K k n) :=
  LibHeckeConverse2.eig_all K (LibDivFun.idk K k) (LibDivFun.sig K k)
    (fun m n hm h => sigk_mul_prime K k hm h)
    (fun p hp r => by
      rw [LibHeckeMult.pp_pow, LibHeckeMult.pp_pow, LibHeckeMult.pp_pow,
        sigk_pp K hp k (r + 2), sigk_pp K hp k (r + 1), sigk_pp K hp k r]
      have hp1 : LibDivFun.sig K k p = LibHeckeSigma.gs K (pw K (castN K p) k) 1 := by
        have h := sigk_pp K hp k 1
        rw [LibHeckeTn.pow_one'] at h; exact h
      rw [hp1, LibHeckeSigma.gs_succ K _ (r + 1), LibHeckeSigma.gs_succ K _ r, LibHeckeSigma.gs_succ K _ 0,
        LibHeckeSigma.gs_zero]
      show _ = K.add (K.mul (K.add K.one (K.mul (pw K (castN K p) k) K.one))
        (K.add K.one (K.mul (pw K (castN K p) k) (LibHeckeSigma.gs K (pw K (castN K p) k) r))))
        (K.neg (K.mul (pw K (castN K p) k) (LibHeckeSigma.gs K (pw K (castN K p) k) r)))
      generalize pw K (castN K p) k = P
      generalize LibHeckeSigma.gs K P r = G
      lib_ring)
    (fun p _ => by
      rw [sigk_zero]
      generalize LibDivFun.idk K k p = C
      generalize LibDivFun.sig K k p = S
      lib_ring)

theorem sigk_rel (k : Nat) {m n : Nat} (hm : 0 < m) (hn : 0 < n) :
    K.mul (LibDivFun.sig K k m) (LibDivFun.sig K k n)
      = sum (toSemi K) (fun d => K.mul (LibDivFun.idk K k d) (LibDivFun.sig K k (cof m d * cof n d))) (divs (fgcd m n)) :=
  LibHeckeRel.hecke_rel K (LibDivFun.idk K k) (LibDivFun.sig K k) (sigk_eig K k) (sigk_one K k) (idk_one K k)
    (idk_mul K k) hm hn

end LibHeckeSigmaK

#print axioms LibHeckeSigmaK.pw_swap
#print axioms LibHeckeSigmaK.sigk_pp
#print axioms LibHeckeSigmaK.idk_one
#print axioms LibHeckeSigmaK.idk_mul
#print axioms LibHeckeSigmaK.sigk_one
#print axioms LibHeckeSigmaK.sigk_zero
#print axioms LibHeckeSigmaK.sigk_mul_prime
#print axioms LibHeckeSigmaK.sigk_eig
#print axioms LibHeckeSigmaK.sigk_rel
