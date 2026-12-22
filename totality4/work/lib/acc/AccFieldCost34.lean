/-
  lib/acc/AccFieldCost34.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), M4 count F34: degree bounds on the
  number of terms of the MOD gate polynomial, replacing the multilinear cap 2^n of AccSatCostB13/B14 (which makes the
  build count exponential in the fan-in). The elementary symmetric polynomial of degree m in n variables has
  C(n, m) ≤ (n + 1)^m terms, so with n inputs
      nT (esymI ys m) ≤ (n + 1)^m                                                              (esym_deg)
      nT (factI k ys i) ≤ 1 + ((n + 1)^((k+1)^i))^k                                            (fact_deg)
      nT (prodE k ys e) ≤ (1 + ((n + 1)^((k+1)^e))^k)^e                                        (prodE_deg)
  — polynomial in the fan-in n for fixed k and e (Beigel–Tarui degrees), quasi-polynomial overall.
    succ_pow_add, esym_deg, fact_deg, pp_mono, prodE_deg
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFieldCost33

namespace LibAccFieldCost34
open LibAccGateI LibAccSubstI LibAccSatCostB7 LibAccSatCostB8 LibAccSatCostB13 LibAccSatCostB14 LibAccLucasB LibAccLayerNorm
  LibAccB3Cube

theorem succ_pow_add (n m : Nat) : (n + 1) ^ (m + 1) + (n + 1) ^ m ≤ (n + 1 + 1) ^ (m + 1) := by
  have h : (n + 1) ^ m ≤ (n + 1 + 1) ^ m := pow_base (Nat.le_succ _) m
  show (n + 1) ^ m * (n + 1) + (n + 1) ^ m ≤ (n + 1 + 1) ^ m * (n + 1 + 1)
  have e : (n + 1) ^ m * (n + 1) + (n + 1) ^ m = (n + 1) ^ m * (n + 1 + 1) := by
    generalize (n + 1) ^ m = x; lib_nat
  rw [e]; exact Nat.mul_le_mul_right _ h

/-- **Terms of the elementary symmetric polynomial.** -/
theorem esym_deg : ∀ (ys : List Nat) (m : Nat), nT (esymI ys m) ≤ (ys.length + 1) ^ m
  | [], 0 => Nat.le_refl 1
  | [], _ + 1 => Nat.zero_le _
  | _ :: _, 0 => Nat.le_refl 1
  | y :: ys, m + 1 => by
    show nT (esymI ys (m + 1) ++ mulI (varI y) (esymI ys m)) ≤ (ys.length + 1 + 1) ^ (m + 1)
    rw [nT_app, nT_mulI, nT_varI, Nat.one_mul]
    exact Nat.le_trans (Nat.add_le_add (esym_deg ys (m + 1)) (esym_deg ys m)) (succ_pow_add ys.length m)

theorem fact_deg (k : Nat) (ys : List Nat) (i : Nat) :
    nT (factI k ys i) ≤ 1 + ((ys.length + 1) ^ pp (k + 1) i) ^ k := by
  show nT (constI 1 ++ scI (-1) (powI (esymI ys _) k)) ≤ _
  rw [nT_neg1, nT_powI]
  exact Nat.add_le_add_left (pow_base (esym_deg ys _) k) 1

theorem pp_mono (p : Nat) (hp : 1 ≤ p) : ∀ {i j : Nat}, i ≤ j → pp p i ≤ pp p j := by
  intro i j h
  match Nat.le.dest h with
  | ⟨c, hc⟩ =>
    subst hc
    induction c with
    | zero => exact Nat.le_refl _
    | succ c ih =>
      exact Nat.le_trans (ih (Nat.le_add_right i c))
        (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.mul_le_mul_right _ hp))

/-- **Terms of the MOD gate product.** -/
theorem prodE_deg (k : Nat) (ys : List Nat) : ∀ e, nT (prodE k ys e) ≤ (1 + ((ys.length + 1) ^ pp (k + 1) e) ^ k) ^ e
  | 0 => Nat.le_refl 1
  | e + 1 => by
    show nT (mulI (prodE k ys e) (factI k ys e)) ≤ (1 + ((ys.length + 1) ^ pp (k + 1) (e + 1)) ^ k) ^ e *
      (1 + ((ys.length + 1) ^ pp (k + 1) (e + 1)) ^ k)
    rw [nT_mulI]
    have hb : 1 + ((ys.length + 1) ^ pp (k + 1) e) ^ k ≤ 1 + ((ys.length + 1) ^ pp (k + 1) (e + 1)) ^ k :=
      Nat.add_le_add_left (pow_base (pow_le_exp' (Nat.le_add_left 1 _) (pp_mono (k + 1) (Nat.le_add_left 1 k)
        (Nat.le_succ e))) k) 1
    exact Nat.mul_le_mul (Nat.le_trans (prodE_deg k ys e) (pow_base hb e)) (Nat.le_trans (fact_deg k ys e) hb)

end LibAccFieldCost34

#print axioms LibAccFieldCost34.succ_pow_add
#print axioms LibAccFieldCost34.esym_deg
#print axioms LibAccFieldCost34.fact_deg
#print axioms LibAccFieldCost34.pp_mono
#print axioms LibAccFieldCost34.prodE_deg
