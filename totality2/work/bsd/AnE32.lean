/-
  bsd/AnE32.lean — BSD goal BB-1q-5b-4 (toward a_n(E32) = the Hecke coefficients): the Dirichlet coefficients of the
  fixed statement for E32 : y^2 = x^3 - x are the coefficients of the multiplicative recursion bsd/AnCongr.anG with
  the local coefficients
      locE 2 k = 1 for k = 0 and 0 for k >= 1          (a_2 = 0 and 2 is bad, bsd/EulerTwo.ap_two)
      locE p k = c_k(a_p, p) for odd p                  (the Euler factor 1/(1 - a_p T + p T^2), bsd/ApkCk.apk_fst)
    apk_two     a_(2^(k+1))(E32) = 0
    loc_prime   (apkPair e32 p k).1 = locE p k at every prime p
    an_e32      an e32 n = anG locE n n
  So a_n(E32) equals the Hecke coefficients once locE p k matches the Hecke side at odd primes
  (bsd/LocalCoef.split_local, inert_local).
  Lean 4 core plus bsd/AnCongr, bsd/ApkCk. Proofs by hand.
-/
import bsd.AnCongr
import bsd.ApkCk

namespace AnE32
open Open.BSDF BB1Stmt LocalCoef

/-- The local coefficients of E32. -/
def locE (p k : Nat) : Int := if p = 2 then (if k = 0 then 1 else 0) else ck (ap e32 p) (Int.ofNat p) k

/-- **a_(2^(k+1))(E32) = 0.** -/
theorem apk_two (k : Nat) : (apkPair e32 2 (k + 1)).1 = 0 := by
  show ap e32 2 * (apkPair e32 2 k).1 - (if goodB e32 2 = true then Int.ofNat 2 else 0) * (apkPair e32 2 k).2 = 0
  rw [EulerTwo.ap_two]
  have hg : goodB e32 2 = false := rfl
  have hn : ¬ (false = true) := fun h => Bool.noConfusion h
  rw [hg, ite_eq_right hn]
  generalize (apkPair e32 2 k).1 = x
  generalize (apkPair e32 2 k).2 = y
  show (0 : Int) * x - 0 * y = 0
  lib_int

/-- **The local coefficients at every prime.** -/
theorem loc_prime (p k : Nat) (hp : LibPrimePow.Prime p) : (apkPair e32 p k).1 = locE p k :=
  match Nat.decEq p 2 with
  | isTrue e => by
    subst e
    cases k with
    | zero =>
      show (1 : Int) = locE 2 0
      unfold locE
      rw [ite_eq_left rfl, ite_eq_left rfl]
    | succ k =>
      rw [apk_two k]
      unfold locE
      have hk : ¬ (k + 1 = 0) := fun h => Nat.noConfusion h
      rw [ite_eq_left rfl, ite_eq_right hk]
  | isFalse ne => by
    rw [ApkCk.apk_fst p (ApkCk.good_odd hp ne)]
    unfold locE
    rw [ite_eq_right ne]

/-- **a_n(E32) is the multiplicative recursion of locE.** -/
theorem an_e32 (n : Nat) : an e32 n = AnCongr.anG locE n n :=
  (AnCongr.an_anG e32 n n).trans (AnCongr.anG_congr _ _ (fun p k hp => loc_prime p k hp) n n)

end AnE32

#print axioms AnE32.locE
#print axioms AnE32.apk_two
#print axioms AnE32.loc_prime
#print axioms AnE32.an_e32
