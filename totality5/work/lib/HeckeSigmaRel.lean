/-
  lib/HeckeSigmaRel.lean — T46 shared library (G1477, agent1 T51): the Hecke relation for σ₁.

    sig_one        σ₁(1) = 1
    sig_zero       σ₁(0) = 0
    sig_mul_prime  (∀ prime q, q ∣ m → q ∤ n), 0 < m ⇒ σ₁(mn) = σ₁(m)σ₁(n)   (n = 0 allowed)
    sig_eig        σ₁ is an eigenvector of every T_p with factor c(p) = p and eigenvalue σ₁(p) = 1 + p
    sigma_rel      for 0 < m, n:  σ₁(m)·σ₁(n) = Σ_{d ∣ gcd(m,n)} d·σ₁((m/d)·(n/d))
  (any commutative ring; the classical identity of the Eisenstein series of weight 2).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HeckeTn
import lib.HeckeConverse2
import lib.HeckeSigma

namespace LibHeckeSigmaRel
open DetChain LibRing LibSum LibDivs LibDivSum LibFastGcd LibCRTList LibHeckeOp LibHeckeEigen LibPrimePow

variable {R : Type} (K : CRing R)

/-- the weight factor c(d) = d. -/
def cN (d : Nat) : R := castN K d

theorem cN_one : cN K 1 = K.one := by show K.add K.one K.zero = K.one; lib_ring

theorem cN_mul (x y : Nat) : cN K (x * y) = K.mul (cN K x) (cN K y) := LibFrob.castN_mul K x y

theorem sig_one : LibDivFun.sig K 1 1 = K.one := by
  rw [LibDivFun.sig_eq, show divs 1 = [1] by decide]
  show K.add (K.mul K.one (K.add K.one K.zero)) K.zero = K.one
  lib_ring

theorem sig_zero : LibDivFun.sig K 1 0 = K.zero := by
  rw [LibDivFun.sig_eq]; rfl

theorem cop_of_primes {m n : Nat} (hm : 0 < m) (_hn : 0 < n) (h : ∀ q, Prime q → q ∣ m → ¬ q ∣ n) : cop m n := by
  intro d hdm hdn
  have hd0 : 0 < d := pos_of_dvd hm hdm
  cases Nat.lt_or_ge d 2 with
  | inl hd2 => exact Nat.le_antisymm (Nat.le_of_lt_succ hd2) hd0
  | inr hd2 =>
    obtain ⟨q, hq, hqd⟩ := exists_prime_dvd d d (Nat.le_refl d) hd2
    exact absurd (dvd_trans' hqd hdn) (h q hq (dvd_trans' hqd hdm))

theorem one_of_primes {m : Nat} (hm : 0 < m) (h : ∀ q, Prime q → q ∣ m → ¬ q ∣ 0) : m = 1 := by
  cases Nat.lt_or_ge m 2 with
  | inl hm2 => exact Nat.le_antisymm (Nat.le_of_lt_succ hm2) hm
  | inr hm2 =>
    obtain ⟨q, hq, hqm⟩ := exists_prime_dvd m m (Nat.le_refl m) hm2
    exact absurd ⟨0, rfl⟩ (h q hq hqm)

theorem sig_mul_prime {m n : Nat} (hm : 0 < m) (h : ∀ q, Prime q → q ∣ m → ¬ q ∣ n) :
    LibDivFun.sig K 1 (m * n) = K.mul (LibDivFun.sig K 1 m) (LibDivFun.sig K 1 n) := by
  cases n with
  | zero =>
    have e := one_of_primes hm h
    subst e
    rw [sig_one]
    generalize LibDivFun.sig K 1 (1 * 0) = x
    show x = K.mul K.one x
    lib_ring
  | succ n' => exact LibDivFun.sig_mult K 1 m (n' + 1) hm (Nat.zero_lt_succ n') (cop_of_primes hm (Nat.zero_lt_succ n') h)

theorem sig_eig : ∀ p, Prime p → ∀ n, hk K p (cN K p) (LibDivFun.sig K 1) n
    = K.mul (LibDivFun.sig K 1 p) (LibDivFun.sig K 1 n) :=
  LibHeckeConverse2.eig_all K (cN K) (LibDivFun.sig K 1)
    (fun m n hm h => sig_mul_prime K hm h)
    (fun p hp r => by
      rw [LibHeckeMult.pp_pow, LibHeckeMult.pp_pow, LibHeckeMult.pp_pow,
        LibHeckeSigma.sig1_pp K hp (r + 2), LibHeckeSigma.sig1_pp K hp (r + 1), LibHeckeSigma.sig1_pp K hp r]
      have hp1 : LibDivFun.sig K 1 p = LibHeckeSigma.gs K (castN K p) 1 := by
        have h := LibHeckeSigma.sig1_pp K hp 1
        rw [LibHeckeTn.pow_one'] at h; exact h
      rw [hp1, LibHeckeSigma.gs_succ K _ (r + 1), LibHeckeSigma.gs_succ K _ r, LibHeckeSigma.gs_succ K _ 0,
        LibHeckeSigma.gs_zero]
      show _ = K.add (K.mul (K.add K.one (K.mul (castN K p) K.one))
        (K.add K.one (K.mul (castN K p) (LibHeckeSigma.gs K (castN K p) r))))
        (K.neg (K.mul (castN K p) (LibHeckeSigma.gs K (castN K p) r)))
      generalize castN K p = P
      generalize LibHeckeSigma.gs K P r = G
      lib_ring)
    (fun p _ => by
      rw [sig_zero]
      generalize cN K p = C
      generalize LibDivFun.sig K 1 p = S
      lib_ring)

theorem sigma_rel {m n : Nat} (hm : 0 < m) (hn : 0 < n) :
    K.mul (LibDivFun.sig K 1 m) (LibDivFun.sig K 1 n)
      = sum (toSemi K) (fun d => K.mul (castN K d) (LibDivFun.sig K 1 (cof m d * cof n d))) (divs (fgcd m n)) :=
  LibHeckeRel.hecke_rel K (cN K) (LibDivFun.sig K 1) (sig_eig K) (sig_one K) (cN_one K) (cN_mul K) hm hn

end LibHeckeSigmaRel

#print axioms LibHeckeSigmaRel.cN_one
#print axioms LibHeckeSigmaRel.cN_mul
#print axioms LibHeckeSigmaRel.sig_one
#print axioms LibHeckeSigmaRel.sig_zero
#print axioms LibHeckeSigmaRel.cop_of_primes
#print axioms LibHeckeSigmaRel.one_of_primes
#print axioms LibHeckeSigmaRel.sig_mul_prime
#print axioms LibHeckeSigmaRel.sig_eig
#print axioms LibHeckeSigmaRel.sigma_rel
