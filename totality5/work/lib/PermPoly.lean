/-
  lib/PermPoly.lean — T46 shared library, cycle 266: permutation polynomials.

  Finite-field data (LibFFSum), q − 1 = n + 1 (n ≥ 1):
    pow_exp_inv     gcd(a, n+1) = 1 ⇒ ∃ e t, a·e = (n+1)t + 1             (CRT.inv_mod)
    pow_perm        gcd(a, q−1) = 1 ⇒ Σ_x f(x^a) = Σ_x f(x),  x ↦ x^a injective   (PowInv)
    hermite_low     σ bijective (inverse τ) ⇒ Σ_x σ(x)^k = 0 for 0 ≤ k < q − 1
    hermite_top     and Σ_x σ(x)^(q−1) = −1                              (easy direction of Hermite's criterion)
  Lean 4 core only, no axioms.
-/
import lib.SumCoeff
import lib.CRT
import lib.PowInv

namespace LibPermPoly
open DetChain LibRing LibSum LibSemi LibFFSum LibFFPoly LibDist LibPoly LibLegSum LibMod

theorem pow_exp_inv {a n : Nat} (hn : 1 ≤ n) (hc : ∀ d, d ∣ a → d ∣ n + 1 → d = 1) : ∃ e t, a * e = (n + 1) * t + 1 := by
  obtain ⟨s, hs⟩ := LibCRT.inv_mod (Nat.zero_lt_succ n) hc
  have h1 : md (n + 1) 1 = 1 := md_of_lt (Nat.zero_lt_succ n) (Nat.succ_le_succ hn)
  rw [h1] at hs
  exact ⟨s, dv (n + 1) (a * s), by have := spec (n + 1) (a * s); rw [hs] at this; exact this⟩

variable {R : Type} [DecidableEq R] (K : CRing R)
variable (hK : NoZD K) (h10 : K.one ≠ K.zero) (els : List R) (hd : Dist els) (hall : ∀ x, x ∈ els) (n : Nat)
  (hlen : els.length = n + 2) (hfer : ∀ x, x ≠ K.zero → pw K x (n + 1) = K.one) (hq : castN K (n + 2) = K.zero)

include hd hall hfer in
theorem pow_perm (hn : 1 ≤ n) (a : Nat) (hc : ∀ d, d ∣ a → d ∣ n + 1 → d = 1) (f : R → R) :
    sum (toSemi K) (fun x => f (pw K x a)) els = sum (toSemi K) f els := by
  obtain ⟨e, t, hae⟩ := pow_exp_inv hn hc
  exact LibPowInv.sum_pow K n hfer els hd hall a e t hae f

include hfer in
theorem pow_inj_cop (hn : 1 ≤ n) (a : Nat) (hc : ∀ d, d ∣ a → d ∣ n + 1 → d = 1) (x y : R) (h : pw K x a = pw K y a) : x = y := by
  obtain ⟨e, t, hae⟩ := pow_exp_inv hn hc
  exact LibPowInv.pow_inj K n hfer a e t hae x y h

include hK h10 hd hall hlen hfer hq in
/-- **Hermite (easy direction):** 0 ≤ k < q − 1 ⇒ Σ_x σ(x)^k = 0. -/
theorem hermite_low (σ τ : R → R) (h1 : ∀ x, σ (τ x) = x) (h2 : ∀ x, τ (σ x) = x) (k : Nat) (hk : k < n + 1) :
    sum (toSemi K) (fun x => pw K (σ x) k) els = K.zero := by
  rw [reindex_bij (toSemi K) els (fun z => onehot_dist_K K z els hd (hall z)) σ τ h1 h2 (fun y => pw K y k)]
  exact powsum_low K hK h10 els hd hall n hlen hfer hq k hk

include hd hall hlen hfer hq in
theorem hermite_top (σ τ : R → R) (h1 : ∀ x, σ (τ x) = x) (h2 : ∀ x, τ (σ x) = x) :
    sum (toSemi K) (fun x => pw K (σ x) (n + 1)) els = K.neg K.one := by
  rw [reindex_bij (toSemi K) els (fun z => onehot_dist_K K z els hd (hall z)) σ τ h1 h2 (fun y => pw K y (n + 1))]
  have := powsum_div K els hd hall n hlen hfer hq 0
  rw [show (n + 1) * (0 + 1) = n + 1 by lib_nat] at this; exact this

end LibPermPoly

#print axioms LibPermPoly.pow_exp_inv
#print axioms LibPermPoly.pow_perm
#print axioms LibPermPoly.pow_inj_cop
#print axioms LibPermPoly.hermite_low
#print axioms LibPermPoly.hermite_top
