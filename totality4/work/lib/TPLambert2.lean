/-
  lib/TPLambert2.lean — T46 shared library, cycle 823 (G787, G788): Lambert series and divisor sums.

    Lm m           X^m·(1 − X^m)⁻¹ ∈ TP N;  coeff_Lm: 1 ≤ n ≤ N ⇒ [Xⁿ] Lm = [m ∣ n]
    lambert        [Xⁿ] Σ_{m=1}^{M} ι(c_m)·Lm = Σ_{m=1}^{M} c_m [m ∣ n]        (1 ≤ n ≤ N)
    divs_sum       Σ_{d ∈ divs n} c_d = Σ_{m=1}^{n} c_m [m ∣ n]                 (matching the divisor list)
    lambert_divs   [Xⁿ] Σ_{m=1}^{n} ι(c_m) Lm = Σ_{d ∣ n} c_d       (σ_k(n) when c_m = m^k)
  Lean 4 core only, no axioms.
-/
import lib.TPLambert
import lib.Divisors

namespace LibTPLambert2
open DetChain LibRing LibSum LibNewton LibCvAlg LibTPoly LibTPChar LibTPInv LibTPLambert

variable {R : Type} (K : CRing R)

def Lm (N m : Nat) : TP R N := (tpR K N).mul (build N (shN K m (dl K K.one))) (build N (gm K m))

theorem coeff_Lm (N : Nat) {m : Nat} (hm : 0 < m) (n : Nat) (h1 : 1 ≤ n) (hn : n ≤ N) :
    coeff K N (Lm K N m) n = gm K m n := by
  show coeff K N ((tpR K N).mul _ _) n = _
  rw [coeff_mul K N _ _ n hn, cv_build_l K N _ _ n hn, cv_build_r K N _ _ n hn]
  cases Nat.lt_or_ge n m with
  | inl h =>
    rw [cv_shN_lo K _ _ m n h, gm_low K hm h1 h]
  | inr h =>
    obtain ⟨j, rfl⟩ := LibNatSub.le_ex h
    rw [Nat.add_comm m j, cv_shN_hi, cv_dl1, gm_shift K hm j]

/-- **Coefficients of the Lambert series.** -/
theorem lambert (N M : Nat) (c : Nat → R) (n : Nat) (h1 : 1 ≤ n) (hn : n ≤ N) :
    coeff K N (sum (toSemi (tpR K N)) (fun j => (tpR K N).mul (iota K N (c (j + 1))) (Lm K N (j + 1))) (rng M)) n
      = sum (toSemi K) (fun j => K.mul (c (j + 1)) (gm K (j + 1) n)) (rng M) := by
  rw [coeff_sum K N _ n hn]
  apply sum_ext (toSemi K); intro j
  rw [coeff_iota_mul K N _ _ n hn, coeff_Lm K N (Nat.zero_lt_succ j) n h1 hn]

theorem qr2 (m n : Nat) (hm : 0 < m) : (LibVal.qr m n).2 = LibMod.md m n := (LibVal.qr_spec hm n).2

/-- **Sum over the divisor list = sum of indicator values.** -/
theorem divs_sum (n : Nat) (c : Nat → R) : ∀ M, sum (toSemi K) c (LibDivs.divsUpTo n M)
    = sum (toSemi K) (fun j => K.mul (c (j + 1)) (gm K (j + 1) n)) (rng M)
  | 0 => rfl
  | M + 1 => by
    show sum (toSemi K) c (LibDivs.divsUpTo n M ++ cond (Nat.beq (LibVal.qr (M + 1) n).2 0) [M + 1] []) = _
    rw [sum_append, divs_sum n c M, sum_rng_succ, qr2 (M + 1) n (Nat.zero_lt_succ M)]
    show _ = K.add _ (K.mul (c (M + 1)) (cond (Nat.beq (LibMod.md (M + 1) n) 0) K.one K.zero))
    cases Nat.beq (LibMod.md (M + 1) n) 0 with
    | true => show _ = K.add _ (K.mul (c (M + 1)) K.one); show K.add _ (K.add (c (M + 1)) K.zero) = _; generalize c (M + 1) = a; generalize sum (toSemi K) _ (rng M) = s; lib_ring
    | false => show K.add _ K.zero = K.add _ (K.mul (c (M + 1)) K.zero); generalize c (M + 1) = a; generalize sum (toSemi K) _ (rng M) = s; lib_ring

/-- **Lambert = divisor sum.** -/
theorem lambert_divs (N : Nat) (c : Nat → R) (n : Nat) (h1 : 1 ≤ n) (hn : n ≤ N) :
    coeff K N (sum (toSemi (tpR K N)) (fun j => (tpR K N).mul (iota K N (c (j + 1))) (Lm K N (j + 1))) (rng n)) n
      = sum (toSemi K) c (LibDivs.divs n) := by
  rw [lambert K N n c n h1 hn]
  exact (divs_sum K n c n).symm

end LibTPLambert2

#print axioms LibTPLambert2.lambert
#print axioms LibTPLambert2.lambert_divs

#print axioms LibTPLambert2.coeff_Lm
#print axioms LibTPLambert2.qr2
#print axioms LibTPLambert2.divs_sum
