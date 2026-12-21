/-
  lib/acc/AccMcspGapParams.lean — T46 shared library, P vs NP cell 5' (S5, GoodW route g1 in work/PNP_MAG.md): the counting
  condition of gap_local in closed form. If every formula of size ≤ s agrees with every table of Ts on at most A of the
  N = 2^n points, the condition reduces to |Ts|·(|forms|·A^k)^m < (N^k)^m (gap_params). With A = N − D (distance ≥ D) and
  N·F·A^k ≤ ... the arithmetic choice k, m is by hand in PNP_MAG; the clean sufficient form gap_simple: if
  2·F·A^k ≤ N^k (k points halve the bad mass) and |Ts| < 2^m, a family of m k-point sets refutes all of Ts.
    sum_const, sum_bound, gap_params, half_pow, gap_simple
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMcspGapLocal

namespace LibAccMcspGapParams
open LibAccMcsp LibAccMcspAnti LibAccMcspSmallAnti LibAccMcspGapLocal

theorem sum_bound {G : Type} (w : G → Nat) (c : Nat) (hw : ∀ g, w g ≤ c) : ∀ gs : List G, sumG w gs ≤ lenX gs * c
  | [] => Nat.le_of_eq (Nat.zero_mul c).symm
  | g :: gs => by
    show w g + sumG w gs ≤ (lenX gs + 1) * c
    have e : (lenX gs + 1) * c = c + lenX gs * c := by generalize lenX gs = a; lib_nat
    rw [e]; exact Nat.add_le_add (hw g) (sum_bound w c hw gs)

theorem sum_bound_mem {G : Type} (w : G → Nat) (c : Nat) : ∀ gs : List G, (∀ g, Mem g gs → w g ≤ c) →
    sumG w gs ≤ lenX gs * c
  | [], _ => Nat.le_of_eq (Nat.zero_mul c).symm
  | g :: gs, hw => by
    show w g + sumG w gs ≤ (lenX gs + 1) * c
    have e : (lenX gs + 1) * c = c + lenX gs * c := by generalize lenX gs = a; lib_nat
    rw [e]; exact Nat.add_le_add (hw g (Or.inl rfl)) (sum_bound_mem w c gs (fun h hm => hw h (Or.inr hm)))

/-- **Closed-form condition.** -/
theorem gap_params (n s k m A : Nat) (Ts : List (List Bool → Bool))
    (hA : ∀ T, Mem T Ts → ∀ f, Mem f (formsB n s) → cntL (agreeP T f) (bitsL n) ≤ A)
    (h : lenX Ts * (lenX (formsB n s) * A ^ k) ^ m < (lenX (bitsL n) ^ k) ^ m) :
    ∃ fam, Mem fam (tup (tup (bitsL n) k) m) ∧ ∀ T, Mem T Ts → ∃ Y, Mem Y fam ∧ antiB n s T Y = true := by
  apply gap_local n s k m Ts
  refine Nat.lt_of_le_of_lt (sum_bound_mem _ _ Ts (fun T hT => pow_le ?_ m)) h
  exact sum_bound_mem _ _ _ (fun f hf => pow_le (hA T hT f hf) k)

theorem half_pow (x y : Nat) (h : 2 * x ≤ y) : ∀ m, 2 ^ m * x ^ m ≤ y ^ m
  | 0 => Nat.le_refl 1
  | m + 1 => by
    show 2 ^ m * 2 * (x ^ m * x) ≤ y ^ m * y
    have e : 2 ^ m * 2 * (x ^ m * x) = (2 ^ m * x ^ m) * (2 * x) := by
      generalize 2 ^ m = a; generalize x ^ m = b; lib_nat
    rw [e]; exact Nat.mul_le_mul (half_pow x y h m) h

theorem pos_pow {y : Nat} (h : 0 < y) : ∀ m, 0 < y ^ m
  | 0 => Nat.zero_lt_one
  | m + 1 => Nat.mul_pos (pos_pow h m) h

theorem lt_mul_r {a b c : Nat} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  have e : (a + 1) * c = a * c + c := by lib_nat
  have h1 : (a + 1) * c ≤ b * c := Nat.mul_le_mul_right c h
  rw [e] at h1
  exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hc) h1

/-- **Sufficient form**: k points halve the bad mass (2·F·A^k ≤ N^k, N^k > 0) and |Ts| < 2^m. -/
theorem gap_simple (n s k m A : Nat) (Ts : List (List Bool → Bool))
    (hA : ∀ T, Mem T Ts → ∀ f, Mem f (formsB n s) → cntL (agreeP T f) (bitsL n) ≤ A)
    (hk : 2 * (lenX (formsB n s) * A ^ k) ≤ lenX (bitsL n) ^ k) (hpos : 0 < lenX (bitsL n) ^ k)
    (hm : lenX Ts < 2 ^ m) :
    ∃ fam, Mem fam (tup (tup (bitsL n) k) m) ∧ ∀ T, Mem T Ts → ∃ Y, Mem Y fam ∧ antiB n s T Y = true := by
  apply gap_params n s k m A Ts hA
  have h2 := half_pow _ _ hk m
  generalize (lenX (formsB n s) * A ^ k) ^ m = b at h2
  generalize lenX (bitsL n) ^ k = y at h2 hpos
  have hy : 0 < y ^ m := pos_pow hpos m
  cases Nat.eq_zero_or_pos b with
  | inl hb => rw [hb, Nat.mul_zero]; exact hy
  | inr hb => exact Nat.lt_of_lt_of_le (lt_mul_r hm hb) h2

end LibAccMcspGapParams

#print axioms LibAccMcspGapParams.sum_bound
#print axioms LibAccMcspGapParams.sum_bound_mem
#print axioms LibAccMcspGapParams.gap_params
#print axioms LibAccMcspGapParams.half_pow
#print axioms LibAccMcspGapParams.pos_pow
#print axioms LibAccMcspGapParams.lt_mul_r
#print axioms LibAccMcspGapParams.gap_simple
