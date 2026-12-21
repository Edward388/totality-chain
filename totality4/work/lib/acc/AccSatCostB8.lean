/-
  lib/acc/AccSatCostB8.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), window 5 request M4 (2026-12-20 09:06),
  eighth piece of the counted build (AccSatCostB): the substitution substI Q r of the layer fold (AccSubstI), counted with
  the products of AccSatCostB7. Every Q i has at most A terms and monomials of at most W indices.
    nT_app, nT_mulC, nT_mulI, nT_scI   term counts: nT (mulI r s) = nT r · nT s
    prodIC, prodI_val, prodI_le, nT_prodI
                                        prodI Q ms with count ≤ |ms| · A^|ms| · (W + 2), and nT ≤ A^|ms|
    substIC, substI_val, substI_le      substI Q r with count ≤ nT r · (D · A^D · (W + 2) + 2 · A^D) when every monomial of
                                        r has at most D indices (A ≥ 1)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSatCostB7

namespace LibAccSatCostB8
open LibAccGateI LibAccSubstI LibAccSatCostB7

theorem nT_app : ∀ r s : List (Int × List Nat), nT (r ++ s) = nT r + nT s
  | [], s => (Nat.zero_add _).symm
  | _ :: r, s => by show nT (r ++ s) + 1 = nT r + 1 + nT s; rw [nT_app r s]; generalize nT r = a; lib_nat

theorem nT_mulI : ∀ r s : List (Int × List Nat), nT (mulI r s) = nT r * nT s
  | [], _ => (Nat.zero_mul _).symm
  | (c, ms) :: r, s => by
    show nT (mulC c ms s ++ mulI r s) = (nT r + 1) * nT s
    rw [nT_app, nT_mulC, nT_mulI r s]; generalize nT s = a; generalize nT r = b; lib_nat

theorem nT_scI (a : Int) : ∀ r, nT (scI a r) = nT r
  | [] => rfl
  | (_, _) :: r => congrArg (· + 1) (nT_scI a r)

/-- prodI with its count. -/
def prodIC (Q : Nat → PolI) : List Nat → PolI × Nat
  | [] => (constI 1, 0)
  | i :: ms => (mulI (Q i) (prodIC Q ms).1, (prodIC Q ms).2 + (mulIC (Q i) (prodIC Q ms).1).2)

theorem prodI_val (Q : Nat → PolI) : ∀ ms, (prodIC Q ms).1 = prodI Q ms
  | [] => rfl
  | i :: ms => by show mulI (Q i) (prodIC Q ms).1 = mulI (Q i) (prodI Q ms); rw [prodI_val Q ms]

theorem pow_ge1 {A : Nat} (hA : 1 ≤ A) : ∀ d : Nat, 1 ≤ A ^ d
  | 0 => Nat.le_refl 1
  | d + 1 => Nat.le_trans (pow_ge1 hA d) (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ hA))

theorem nT_prodI (Q : Nat → PolI) (A : Nat) (hQ : ∀ i, nT (Q i) ≤ A) : ∀ ms : List Nat, nT (prodI Q ms) ≤ A ^ ms.length
  | [] => Nat.le_refl 1
  | i :: ms => by
    show nT (mulI (Q i) (prodI Q ms)) ≤ A ^ ms.length * A
    rw [nT_mulI, Nat.mul_comm]
    exact Nat.mul_le_mul (nT_prodI Q A hQ ms) (hQ i)

theorem ar_prod (c m d A V : Nat) (hA : 1 ≤ A) (hc : c ≤ d * A ^ d * V) (hm : m ≤ A * A ^ d * V) :
    c + m ≤ (d + 1) * A ^ (d + 1) * V := by
  have e : A ^ (d + 1) = A ^ d * A := rfl
  rw [e]
  generalize A ^ d = P at hc hm
  have h1 : d * P * V ≤ d * (P * A) * V :=
    Nat.mul_le_mul_right V (Nat.mul_le_mul_left d (Nat.le_trans (Nat.le_of_eq (Nat.mul_one P).symm) (Nat.mul_le_mul_left P hA)))
  refine Nat.le_trans (Nat.add_le_add (Nat.le_trans hc h1) hm) (Nat.le_of_eq ?_)
  lib_nat

theorem prodI_le (Q : Nat → PolI) (A W : Nat) (hA : 1 ≤ A) (hQ : ∀ i, nT (Q i) ≤ A) (hW : ∀ i, WdLe W (Q i)) :
    ∀ ms : List Nat, (prodIC Q ms).2 ≤ ms.length * A ^ ms.length * (W + 2)
  | [] => Nat.zero_le _
  | i :: ms => by
    show (prodIC Q ms).2 + (mulIC (Q i) (prodIC Q ms).1).2 ≤ (ms.length + 1) * A ^ (ms.length + 1) * (W + 2)
    have hm := mulI_le W (Q i) (prodIC Q ms).1 (hW i)
    rw [prodI_val] at hm
    have hm' : (mulIC (Q i) (prodIC Q ms).1).2 ≤ A * A ^ ms.length * (W + 2) := by
      rw [← prodI_val Q ms] at hm
      exact Nat.le_trans hm (Nat.mul_le_mul_right _ (Nat.mul_le_mul (hQ i)
        (by rw [prodI_val]; exact nT_prodI Q A hQ ms)))
    exact ar_prod _ _ _ _ _ hA (prodI_le Q A W hA hQ hW ms) hm'

/-- substI with its count: products, scaling, and the copy of each block. -/
def substIC (Q : Nat → PolI) : PolI → PolI × Nat
  | [] => ([], 0)
  | (c, ms) :: r => (scI c (prodIC Q ms).1 ++ (substIC Q r).1,
      (substIC Q r).2 + ((prodIC Q ms).2 + nT (prodIC Q ms).1 + nT (scI c (prodIC Q ms).1)))

theorem substI_val (Q : Nat → PolI) : ∀ r, (substIC Q r).1 = substI Q r
  | [] => rfl
  | (c, ms) :: r => by
    show scI c (prodIC Q ms).1 ++ (substIC Q r).1 = scI c (prodI Q ms) ++ substI Q r
    rw [prodI_val, substI_val Q r]

theorem pow_mono_e {A : Nat} (hA : 1 ≤ A) {a b : Nat} (h : a ≤ b) : A ^ a ≤ A ^ b :=
  match Nat.le.dest h with
  | ⟨k, hk⟩ => by
    subst hk
    induction k with
    | zero => exact Nat.le_refl _
    | succ k ih =>
      exact Nat.le_trans (ih (Nat.le_add_right a k))
        (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ hA))

/-- **Counted substitution.** -/
theorem substI_le (Q : Nat → PolI) (A W D : Nat) (hA : 1 ≤ A) (hQ : ∀ i, nT (Q i) ≤ A) (hW : ∀ i, WdLe W (Q i)) :
    ∀ r, WdLe D r → (substIC Q r).2 ≤ nT r * (D * A ^ D * (W + 2) + 2 * A ^ D)
  | [], _ => Nat.zero_le _
  | (c, ms) :: r, ⟨hl, hr⟩ => by
    show (substIC Q r).2 + ((prodIC Q ms).2 + nT (prodIC Q ms).1 + nT (scI c (prodIC Q ms).1)) ≤
      (nT r + 1) * (D * A ^ D * (W + 2) + 2 * A ^ D)
    rw [nT_scI, prodI_val]
    have h1 : (prodIC Q ms).2 ≤ D * A ^ D * (W + 2) :=
      Nat.le_trans (prodI_le Q A W hA hQ hW ms)
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul hl (pow_mono_e hA hl)))
    have h2 : nT (prodI Q ms) ≤ A ^ D := Nat.le_trans (nT_prodI Q A hQ ms) (pow_mono_e hA hl)
    have ih := substI_le Q A W D hA hQ hW r hr
    refine Nat.le_trans (Nat.add_le_add ih (Nat.add_le_add (Nat.add_le_add h1 h2) h2)) (Nat.le_of_eq ?_)
    generalize D * A ^ D * (W + 2) = X
    generalize A ^ D = Y
    lib_nat

end LibAccSatCostB8

#print axioms LibAccSatCostB8.nT_app
#print axioms LibAccSatCostB8.nT_mulI
#print axioms LibAccSatCostB8.nT_scI
#print axioms LibAccSatCostB8.prodI_val
#print axioms LibAccSatCostB8.pow_ge1
#print axioms LibAccSatCostB8.nT_prodI
#print axioms LibAccSatCostB8.ar_prod
#print axioms LibAccSatCostB8.prodI_le
#print axioms LibAccSatCostB8.substI_val
#print axioms LibAccSatCostB8.pow_mono_e
#print axioms LibAccSatCostB8.substI_le
