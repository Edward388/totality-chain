/-
  bsd/Supersingular.lean — T39 cycle 61: first piece of "a_p = 0 for y² = x³ − Dx at p ≡ 3 (mod 4)".

  Lean 4 core plus ESChain (legV), QRChain (Euler criterion, legB_iff) and bsd/Congruent2pE (mul_pow').
  For p = h + h + 1 with h odd (p ≡ 3 mod 4), writing −1 as p − 1 = h + h:
    neg_flip    p ∤ a ⇒ legB(−a) = ¬ legB(a)        (−1 is a non-residue, Euler multiplicativity)
    leg_pair    legV(a) + legV(−a) = 2   for every a  (values 1+1, 2+0 or 0+2)
  Next: with the reflection x ↦ −x, f(−x) = −f(x) for f = x³ − Dx, Σ_x legV(f(x)) = p, so #E(F_p) = p + 1.
-/
import ESChain
import bsd.Congruent2pE

namespace Supersingular
open FTAChain FrobChain QRChain ESChain Congruent2pE

theorem ite_no {α : Type} (c : Prop) [d : Decidable c] (x y : α) (h : ¬ c) : (if c then x else y) = y := by
  cases d with
  | isFalse _ => rfl
  | isTrue hc => exact absurd hc h

theorem neg_flip (n a : Nat) (hp : Pr ((n + n + 1) + (n + n + 1) + 1))
    (ha : ¬ Dv ((n + n + 1) + (n + n + 1) + 1) a) :
    legB ((n + n + 1) + (n + n + 1) + 1) (((n + n + 1) + (n + n + 1)) * a)
      = !legB ((n + n + 1) + (n + n + 1) + 1) a := by
  let h := n + n + 1
  have hna : ¬ Dv (h + h + 1) ((h + h) * a) := fun hd =>
    match euclid _ _ _ hp hd with
    | Or.inl d => not_dv_of_lt _ _ (hh_pos h hp) (Nat.lt_succ_self _) d
    | Or.inr d => ha d
  have hm : rem (h + h + 1) (((h + h) * a) ^ h) = rem (h + h + 1) ((h + h) * a ^ h) := by
    rw [mul_pow']
    exact rem_mul_congr (h + h) _ _ _ ((neg_pow_odd h n hp).trans (rem_of_lt _ _ (Nat.lt_succ_self _)).symm)
  have iA := (legB_iff (h + h) a).trans (euler_iff h a hp ha).symm
  have iB := (legB_iff (h + h) ((h + h) * a)).trans (euler_iff h _ hp hna).symm
  cases euler_pm h a hp ha with
  | inl e1 =>
    have tB : rem (h + h + 1) (((h + h) * a) ^ h) = h + h := by
      rw [hm, rem_mul_congr' (h + h) _ _ _ (e1.trans (rem_one _ (hh_pos h hp)).symm), Nat.mul_one]
      exact rem_of_lt _ _ (Nat.lt_succ_self _)
    have bA : legB (h + h + 1) a = true := iA.mpr e1
    have bB : legB (h + h + 1) ((h + h) * a) = false := by
      cases hb : legB (h + h + 1) ((h + h) * a) with
      | false => rfl
      | true => exact absurd ((iB.mp hb).symm.trans tB) (fun e => par_one_ne h e.symm)
    show legB (h + h + 1) ((h + h) * a) = !legB (h + h + 1) a
    rw [bA, bB]; rfl
  | inr e2 =>
    have e2' : rem (h + h + 1) (a ^ h) = h + h := e2
    have tB : rem (h + h + 1) (((h + h) * a) ^ h) = 1 := by
      rw [hm, rem_mul_congr' (h + h) _ _ _ (e2'.trans (rem_of_lt _ _ (Nat.lt_succ_self _)).symm)]
      exact neg_sq' h hp
    have bB : legB (h + h + 1) ((h + h) * a) = true := iB.mpr tB
    have bA : legB (h + h + 1) a = false := by
      cases hb : legB (h + h + 1) a with
      | false => rfl
      | true => exact absurd ((iA.mp hb).symm.trans e2') (fun e => par_one_ne h e.symm)
    show legB (h + h + 1) ((h + h) * a) = !legB (h + h + 1) a
    rw [bA, bB]; rfl

/-- **legV(a) + legV(−a) = 2** at p ≡ 3 (mod 4). -/
theorem leg_pair (n a : Nat) (hp : Pr ((n + n + 1) + (n + n + 1) + 1)) :
    legV ((n + n + 1) + (n + n + 1) + 1) a
      + legV ((n + n + 1) + (n + n + 1) + 1) (((n + n + 1) + (n + n + 1)) * a) = 2 := by
  let h := n + n + 1
  show legV (h + h + 1) a + legV (h + h + 1) ((h + h) * a) = 2
  unfold legV
  cases hz : rem (h + h + 1) a with
  | zero =>
    have hz2 : rem (h + h + 1) ((h + h) * a) = 0 :=
      rem_zero_of_dv _ _ (dv_mul_left _ _ _ (dv_of_rem_zero _ _ hz))
    rw [hz2]; rfl
  | succ k =>
    have ha : ¬ Dv (h + h + 1) a := fun d => Nat.noConfusion ((rem_zero_of_dv _ _ d).symm.trans hz)
    have hz2 : rem (h + h + 1) ((h + h) * a) ≠ 0 := fun e =>
      match euclid _ _ _ hp (dv_of_rem_zero _ _ e) with
      | Or.inl d => not_dv_of_lt _ _ (hh_pos h hp) (Nat.lt_succ_self _) d
      | Or.inr d => ha d
    rw [ite_no _ _ _ hz2, neg_flip n a hp ha]
    show (if k + 1 = 0 then 1 else cond (legB (h + h + 1) a) 2 0) + cond (!legB (h + h + 1) a) 2 0 = 2
    rw [ite_no _ _ _ (fun e => Nat.noConfusion e)]
    cases legB (h + h + 1) a <;> rfl

end Supersingular

#print axioms Supersingular.ite_no
#print axioms Supersingular.neg_flip
#print axioms Supersingular.leg_pair
