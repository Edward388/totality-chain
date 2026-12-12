/-
  lib/FFCount.lean — T46 shared library, cycle 66: counting zeros mod p over a finite field (the one-variable core of Chevalley–Warning).

  finite field data from LibFFSum (els, q = n + 2, Fermat, q·1 = 0):
    ind_zero           [y = 0] = 1 − y^(q−1)
    count_zeros_mod    #{x : g x = 0} ≡ −Σ_x g(x)^(q−1)        (in K, for every function g)
    powsum_value       Σ_x x^j = −[j > 0 ∧ (q−1) ∣ j]          (all j)
    powPol, ev_powPol  powers of a polynomial and their values
  Hence the number of zeros of f mod p = the sum of the coefficients [x^(t(q−1))] of f^(q−1) (a_p mod p in the HasseCM style).

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.FFInst

namespace LibFFCount
open DetChain LibRing LibSum LibSemi LibPoly LibLegSum LibDist LibFFSum LibFFPoly

variable {R : Type} [DecidableEq R] (K : CRing R)

/-- Power of a polynomial. -/
def powPol (f : List R) : Nat → List R
  | 0 => [K.one]
  | k + 1 => mulP K (powPol f k) f

omit [DecidableEq R] in
theorem ev_powPol (f : List R) (x : R) : ∀ k, ev K (powPol K f k) x = pw K (ev K f x) k
  | 0 => by show K.add K.one (K.mul x K.zero) = K.one; lib_ring
  | k + 1 => by
    show ev K (mulP K (powPol K f k) f) x = K.mul (pw K (ev K f x) k) (ev K f x)
    rw [ev_mulP, ev_powPol f x k]

variable (hK : NoZD K) (h10 : K.one ≠ K.zero) (els : List R) (hd : Dist els) (hall : ∀ x, x ∈ els) (n : Nat)
  (hlen : els.length = n + 2) (hfer : ∀ x, x ≠ K.zero → pw K x (n + 1) = K.one) (hq : castN K (n + 2) = K.zero)

include hfer in
/-- [y = 0] = 1 − y^(q−1). -/
theorem ind_zero (y : R) : indK (toSemi K) (decide (y = K.zero)) = sub K K.one (pw K y (n + 1)) := by
  by_cases h : y = K.zero
  · rw [decide_eq_true h, h]
    show K.one = sub K K.one (K.mul (pw K K.zero n) K.zero); lib_ring
  · rw [decide_eq_false h, hfer y h]; show K.zero = sub K K.one K.one; lib_ring

include hfer hlen hq in
/-- **Counting zeros mod p.** castN #{x : g x = 0} = −Σ_x g(x)^(q−1). -/
theorem count_zeros_mod (g : R → R) :
    sum (toSemi K) (fun x => indK (toSemi K) (decide (g x = K.zero))) els
      = K.neg (sum (toSemi K) (fun x => pw K (g x) (n + 1)) els) := by
  rw [sum_ext (toSemi K) _ _ (fun x => ind_zero K n hfer (g x)), sum_sub K (fun _ => K.one) (fun x => pw K (g x) (n + 1)) els]
  have h1 : sum (toSemi K) (fun _ => K.one) els = castN K (n + 2) := by
    have : ∀ l : List R, sum (toSemi K) (fun _ => K.one) l = castN K l.length := by
      intro l; induction l with
      | nil => rfl
      | cons a l ih => show K.add K.one _ = K.add K.one _; rw [ih]
    rw [this, hlen]
  rw [h1, hq]; lib_ring

include hK h10 hd hall hlen hfer hq in
/-- **All power sums.** Σ_x x^j = 0 (j = 0 or (q−1) ∤ j), −1 (j > 0, (q−1) ∣ j). -/
theorem powsum_value (j : Nat) :
    sum (toSemi K) (fun x => pw K x j) els
      = cond (decide (0 < j) && decide (LibMod.md (n + 1) j = 0)) (K.neg K.one) K.zero := by
  cases j with
  | zero => exact powsum_zero_k K els n hlen hq
  | succ j' =>
    by_cases hr : LibMod.md (n + 1) (j' + 1) = 0
    · rw [decide_eq_true hr, show decide (0 < j' + 1) = true from decide_eq_true (Nat.succ_le_succ (Nat.zero_le j'))]
      show sum (toSemi K) (fun x => pw K x (j' + 1)) els = K.neg K.one
      -- j' + 1 = (n+1)·d, d ≥ 1
      have hs := LibMod.spec (n + 1) (j' + 1)
      rw [hr] at hs
      obtain ⟨d', hd'⟩ : ∃ d', LibMod.dv (n + 1) (j' + 1) = d' + 1 := by
        cases hdv : LibMod.dv (n + 1) (j' + 1) with
        | zero => rw [hdv] at hs; exact absurd hs (by rw [show (n + 1) * 0 + 0 = 0 by lib_nat]; exact Nat.noConfusion)
        | succ d' => exact ⟨d', rfl⟩
      rw [hd', show (n + 1) * (d' + 1) + 0 = (n + 1) * (d' + 1) by lib_nat] at hs
      rw [hs]
      exact powsum_div K els hd hall n hlen hfer hq d'
    · rw [decide_eq_false hr]
      show sum (toSemi K) (fun x => pw K x (j' + 1)) els = cond (decide (0 < j' + 1) && false) (K.neg K.one) K.zero
      rw [Bool.and_false]
      obtain ⟨g, hg0, hg⟩ := exists_nontriv K hK els hd hall n hlen hfer h10 (j' + 1)
        (LibOrd.pos_of_ne_zero hr)
      exact powsum_nontriv K hK els hd hall n hfer (j' + 1) g hg0 hg

end LibFFCount

#print axioms LibFFCount.ev_powPol
#print axioms LibFFCount.ind_zero
#print axioms LibFFCount.count_zeros_mod
#print axioms LibFFCount.powsum_value
