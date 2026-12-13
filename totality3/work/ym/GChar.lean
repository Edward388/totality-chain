/-
  ym/GChar — T45C-CL1-G-d step 1: character data of a compact group, and the cone bound on it.
  A group G (YMChain.Grp) with a one-link integral μ (Strip2D.Lin, normalised, left invariant) and L real
  irreducible characters: levels l_i, dimensions d_i ≥ 0, class functions χ_i : G → R with |χ_i(g)| ≤ d_i and the
  orthogonality μ(χ_i χ_j) = δ_ij (ym/CharOrthH proves it from irreducibility).  For a weight
  w(g) = Σ_{i<L} a_i χ_i(g):
    lin_sum    μ(Σ_i f_i) = Σ_i μ(f_i)
    coef_sum   μ(w χ_k) = Σ_{i<L} a_i μ(χ_i χ_k)   (= a_k by orthogonality)
    sum_delta  Σ_{i<n} a_i δ_ik = a_k (structural Nat.beq lemmas, no Nat.beq_refl)
    coef_eq    μ(w χ_k) = a_k for k < L
    w_fluct    cone coefficients 0 ≤ a_i ≤ A d_i y^{l_i} ⇒ |w(g)| ≤ A Σ_i d_i² y^{l_i} for every g (ym/ConeGapG)
  Lean 4 core only, no axioms.
-/
import ym.ConeGapG
import ym.CharOrthH
import ym.DimLev

namespace GChar

open YMChain LinkIntegral ExpProdE Strip2D

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) {G : Type} (Gp : Grp G)

/-- character data of G on L irreducibles -/
structure Chars (μ : (G → R) → R) (L : Nat) where
  lev : Nat → Nat
  d : Nat → R
  chi : Nat → G → R
  d_nn : ∀ i, O.le K.zero (d i)
  bd : ∀ i g, O.le (K.neg (d i)) (chi i g) ∧ O.le (chi i g) (d i)
  cls : ∀ i g x, chi i (Gp.mul (Gp.mul x g) (Gp.inv x)) = chi i g
  orth : ∀ i j, i < L → j < L → μ (fun g => K.mul (chi i g) (chi j g)) = cond (Nat.beq i j) K.one K.zero

theorem lin_sum (μ : (G → R) → R) (hμ : Lin K μ) (f : Nat → G → R) : ∀ n,
    μ (fun g => sumR K (fun i => f i g) n) = sumR K (fun i => μ (f i)) n
  | 0 => hμ.zero
  | n + 1 => by
    show μ (fun g => K.add (sumR K (fun i => f i g) n) (f n g)) = K.add (sumR K (fun i => μ (f i)) n) (μ (f n))
    rw [hμ.add (fun g => sumR K (fun i => f i g) n) (f n), lin_sum μ hμ f n]

theorem coef_sum (μ : (G → R) → R) (hμ : Lin K μ) (a : Nat → R) (chi : Nat → G → R) (k L : Nat) :
    μ (fun g => K.mul (sumR K (fun i => K.mul (a i) (chi i g)) L) (chi k g)) =
      sumR K (fun i => K.mul (a i) (μ (fun g => K.mul (chi i g) (chi k g)))) L := by
  have e : ∀ g, K.mul (sumR K (fun i => K.mul (a i) (chi i g)) L) (chi k g) =
      sumR K (fun i => K.mul (a i) (K.mul (chi i g) (chi k g))) L := by
    intro g
    have s := DimLev.sum_mul_r K (fun i => K.mul (a i) (chi i g)) (chi k g) L
    rw [← s]
    exact ExpProdE.sumR_ext K _ _ (fun i => K.mul_assoc _ _ _) L
  rw [hμ.ext _ _ e, lin_sum K μ hμ (fun i g => K.mul (a i) (K.mul (chi i g) (chi k g))) L]
  exact ExpProdE.sumR_ext K _ _ (fun i => hμ.smul (a i) (fun g => K.mul (chi i g) (chi k g))) L

theorem sumR_congr_lt (f g : Nat → R) : ∀ n, (∀ i, i < n → f i = g i) → sumR K f n = sumR K g n
  | 0, _ => rfl
  | n + 1, h => by
    show K.add (sumR K f n) (f n) = K.add (sumR K g n) (g n)
    rw [sumR_congr_lt f g n (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self n))), h n (Nat.lt_succ_self n)]

theorem beq_self : ∀ i : Nat, Nat.beq i i = true
  | 0 => rfl
  | i + 1 => beq_self i

theorem beq_lt : ∀ i k : Nat, i < k → Nat.beq i k = false
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | i + 1, k + 1, h => beq_lt i k (Nat.lt_of_succ_lt_succ h)

theorem beq_gt : ∀ i k : Nat, k < i → Nat.beq i k = false
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, h => absurd h (Nat.not_succ_le_zero _)
  | _ + 1, 0, _ => rfl
  | i + 1, k + 1, h => beq_gt i k (Nat.lt_of_succ_lt_succ h)

theorem le_cases : ∀ k n : Nat, k ≤ n → k = n ∨ k < n
  | 0, 0, _ => Or.inl rfl
  | 0, _ + 1, _ => Or.inr (Nat.succ_pos _)
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | k + 1, n + 1, h =>
    match le_cases k n (Nat.le_of_succ_le_succ h) with
    | Or.inl e => Or.inl (congrArg Nat.succ e)
    | Or.inr l => Or.inr (Nat.succ_lt_succ l)

/-- Σ_{i<n} a_i δ_ik vanishes when every i < n differs from k (k ≥ n) -/
theorem sum_delta0 (a : Nat → R) (k : Nat) : ∀ n, n ≤ k →
    sumR K (fun i => K.mul (a i) (cond (Nat.beq i k) K.one K.zero)) n = K.zero
  | 0, _ => rfl
  | n + 1, h => by
    show K.add (sumR K (fun i => K.mul (a i) (cond (Nat.beq i k) K.one K.zero)) n)
      (K.mul (a n) (cond (Nat.beq n k) K.one K.zero)) = K.zero
    rw [sum_delta0 a k n (Nat.le_of_succ_le h), beq_lt n k h]
    show K.add K.zero (K.mul (a n) K.zero) = K.zero
    lib_ring

/-- **Σ_{i<n} a_i δ_ik = a_k** for k < n -/
theorem sum_delta (a : Nat → R) (k : Nat) : ∀ n, k < n →
    sumR K (fun i => K.mul (a i) (cond (Nat.beq i k) K.one K.zero)) n = a k
  | 0, h => absurd h (Nat.not_succ_le_zero _)
  | n + 1, h => by
    show K.add (sumR K (fun i => K.mul (a i) (cond (Nat.beq i k) K.one K.zero)) n)
      (K.mul (a n) (cond (Nat.beq n k) K.one K.zero)) = a k
    cases le_cases k n (Nat.le_of_succ_le_succ h) with
    | inl e =>
      rw [sum_delta0 K a k n (Nat.le_of_eq e.symm), ← e, beq_self k]
      show K.add K.zero (K.mul (a k) K.one) = a k
      lib_ring
    | inr l =>
      rw [sum_delta a k n l, beq_gt n k l]
      show K.add (a k) (K.mul (a n) K.zero) = a k
      lib_ring

/-- **the coefficients are recovered**: μ(w χ_k) = a_k -/
theorem coef_eq (μ : (G → R) → R) (hμ : Lin K μ) (L : Nat) (C : Chars K O Gp μ L) (a : Nat → R) (k : Nat)
    (hk : k < L) :
    μ (fun g => K.mul (sumR K (fun i => K.mul (a i) (C.chi i g)) L) (C.chi k g)) = a k := by
  rw [coef_sum K μ hμ a C.chi k L]
  have e : ∀ i, i < L → K.mul (a i) (μ (fun g => K.mul (C.chi i g) (C.chi k g))) =
      K.mul (a i) (cond (Nat.beq i k) K.one K.zero) := fun i hi => by rw [C.orth i k hi hk]
  rw [sumR_congr_lt K _ _ L e]
  exact sum_delta K a k L hk

/-- **cone coefficients ⇒ the weight fluctuates by at most A Σ d_i² y^{l_i}** -/
theorem w_fluct (μ : (G → R) → R) (L : Nat) (C : Chars K O Gp μ L) (A y : R) (a : Nat → R)
    (ha0 : ∀ i, O.le K.zero (a i)) (ha : ∀ i, O.le (a i) (K.mul (K.mul A (C.d i)) (pwR K y (C.lev i)))) (g : G) :
    O.le (K.neg (K.mul A (sumR K (fun i => K.mul (K.mul (C.d i) (C.d i)) (pwR K y (C.lev i))) L)))
        (sumR K (fun i => K.mul (a i) (C.chi i g)) L) ∧
      O.le (sumR K (fun i => K.mul (a i) (C.chi i g)) L)
        (K.mul A (sumR K (fun i => K.mul (K.mul (C.d i) (C.d i)) (pwR K y (C.lev i))) L)) :=
  ConeGapG.cone_abs K O A y C.lev C.d a (fun i => C.chi i g) C.d_nn ha0 ha (fun i => C.bd i g) L

end GChar

#print axioms GChar.lin_sum
#print axioms GChar.coef_sum
#print axioms GChar.sumR_congr_lt
#print axioms GChar.sum_delta
#print axioms GChar.coef_eq
#print axioms GChar.w_fluct
