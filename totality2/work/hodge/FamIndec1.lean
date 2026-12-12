/-
  hodge/FamIndec1.lean — T41 cycle 1157 (goal G749c, piece K2): the unit sums of a coset element over the units
  t_i = 1 + 14i of Z/14p. For x = 1 + 14k with gcd(x, p) = 1, and t* = 1 + 14·i₀ = p·x₀ (i₀ < p):
    avg_all    Σ_{i<p} ⟨(1 + 14i)·x⟩_{14p} = p + 14·Σ_{i<p} i
    omit_term  ⟨t*·x⟩_{14p} = t*
    avg_omit   Σ_{i<p, i≠i₀} ⟨(1 + 14i)·x⟩_{14p} + t* = p + 14·Σ_{i<p} i
  Averaging the balance condition of a split part over these p − 1 units (FamIndec2) forces t* = p.

  Lean 4 core plus hodge/FamArith (sumF_replace), hodge/FamMod (mod_split), hodge/PermSum (perm_sum).
-/
import hodge.FamBal

namespace FamIndec1
open GcdHand ModHand OrbitSum APPairGen PermSum FamMod FamArith Indecomp

theorem avg_all (p k : Nat) (hp : 0 < p) (hx : Nat.gcd (1 + 14 * k) p = 1) :
    sumF (fun i => ((1 + 14 * i) * (1 + 14 * k)) % (14 * p)) p = p + 14 * sumF (fun i => i) p := by
  have e : ∀ i, ((1 + 14 * i) * (1 + 14 * k)) % (14 * p) = 1 + 14 * ((k + (1 + 14 * k) * i) % p) := by
    intro i
    have e1 : (1 + 14 * i) * (1 + 14 * k) = 1 + 14 * (k + (1 + 14 * k) * i) := by lib_nat
    rw [e1, mod_split 1 _ p hp (Nat.succ_lt_succ (Nat.succ_pos 12))]
  rw [sumF_congr _ _ e p, sumF_lin, perm_sum p (1 + 14 * k) k hp hx]
  lib_nat

theorem omit_term (p i0 x0 k : Nat) (hi : i0 < p) (ht : 1 + 14 * i0 = p * x0) :
    ((1 + 14 * i0) * (1 + 14 * k)) % (14 * p) = 1 + 14 * i0 := by
  have hp : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le i0) hi
  have e : (1 + 14 * i0) * (1 + 14 * k) = (1 + 14 * i0) + (k * x0) * (14 * p) := by
    calc (1 + 14 * i0) * (1 + 14 * k) = (1 + 14 * i0) + 14 * k * (1 + 14 * i0) := by lib_nat
      _ = (1 + 14 * i0) + 14 * k * (p * x0) := by rw [ht]
      _ = _ := by lib_nat
  rw [e, add_mul_mod' _ _ (Nat.mul_pos (Nat.succ_pos 13) hp)]
  apply mod_lt'
  have h1 : 1 + 14 * i0 < 14 + 14 * i0 := Nat.add_lt_add_right (Nat.succ_lt_succ (Nat.succ_pos 12)) _
  have h2 : 14 + 14 * i0 ≤ 14 * p := by
    have : 14 * (i0 + 1) ≤ 14 * p := Nat.mul_le_mul_left 14 hi
    have e2 : 14 * (i0 + 1) = 14 + 14 * i0 := by lib_nat
    rw [e2] at this; exact this
  exact Nat.lt_of_lt_of_le h1 h2

/-- the sum over the units t_i, i ≠ i₀ (as a sumF with the i₀ term set to 0) -/
def omitS (p i0 k : Nat) : Nat :=
  sumF (fun i => if Nat.beq i i0 then 0 else ((1 + 14 * i) * (1 + 14 * k)) % (14 * p)) p

theorem avg_omit (p i0 x0 k : Nat) (hi : i0 < p) (ht : 1 + 14 * i0 = p * x0) (hx : Nat.gcd (1 + 14 * k) p = 1) :
    omitS p i0 k + (1 + 14 * i0) = p + 14 * sumF (fun i => i) p := by
  have hp : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le i0) hi
  have rep := sumF_replace (fun i => if Nat.beq i i0 then 0 else ((1 + 14 * i) * (1 + 14 * k)) % (14 * p))
    (fun i => ((1 + 14 * i) * (1 + 14 * k)) % (14 * p)) i0 (fun i hne => by
      have : Nat.beq i i0 = false := by
        cases e : Nat.beq i i0 with
        | false => rfl
        | true => exact absurd (Nat.eq_of_beq_eq_true e) hne
      show (if Nat.beq i i0 = true then 0 else _) = _
      rw [this]; rfl) p hi
  have rep' : omitS p i0 k + ((1 + 14 * i0) * (1 + 14 * k)) % (14 * p)
      = sumF (fun i => ((1 + 14 * i) * (1 + 14 * k)) % (14 * p)) p + (if Nat.beq i0 i0 = true then 0 else ((1 + 14 * i0) * (1 + 14 * k)) % (14 * p)) := rep
  rw [FamBal.beq_refl' i0, omit_term p i0 x0 k hi ht, avg_all p k hp hx] at rep'
  exact rep'

end FamIndec1

#print axioms FamIndec1.avg_all
#print axioms FamIndec1.omit_term
#print axioms FamIndec1.avg_omit
