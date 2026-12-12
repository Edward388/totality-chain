/-
  hodge/CosetAvg.lean — T41 cycle 1914 (goal G862c, step 1): unit sums over the cosets ρ·H of
  H = {1 + 14i} in (Z/14p)^×, written as t_j = ρ + 14j (j < p), generalising FamIndec1 from ρ = 1, x ≡ 1 (mod 14)
  to any ρ and any c:
    coset_all   gcd(c, p) = 1:  Σ_{j<p} ⟨(ρ + 14j)·c⟩_{14p} = p·⟨ρc⟩_14 + 14·Σ_{i<p} i
    coset_term  c = p·e:         ⟨(ρ + 14j)·c⟩_{14p} = p·⟨ρe⟩_14 for every j
    omit_gen    ρ + 14j₀ = p·y:  ⟨(ρ + 14j₀)·c⟩_{14p} = p·⟨yc⟩_14
    coset_omit  Σ_{j<p, j≠j₀} ⟨(ρ + 14j)·c⟩_{14p} + p·⟨yc⟩_14 = p·⟨ρc⟩_14 + 14·Σ_{i<p} i   (gcd(c, p) = 1)
  So the coset-averaged balance condition of a list depends only on residues mod 14 (HODGE_LOG cycle 1914).

  Lean 4 core plus hodge/FamIndec1 (FamMod.mod_split, PermSum.perm_sum, FamArith.sumF_replace); no axioms.
-/
import hodge.FamIndec1

namespace CosetAvg
open GcdHand ModHand OrbitSum APPairGen PermSum FamMod FamArith Indecomp

theorem lt14 (r p : Nat) (hr : r < 14) (hp : 0 < p) : p * r < 14 * p := by
  rw [Nat.mul_comm 14 p]
  exact Nat.mul_lt_mul_of_le_of_lt (Nat.le_refl p) hr hp

theorem coset_all (p ρ c : Nat) (hp : 0 < p) (hx : Nat.gcd c p = 1) :
    sumF (fun j => ((ρ + 14 * j) * c) % (14 * p)) p = p * ((ρ * c) % 14) + 14 * sumF (fun i => i) p := by
  have hr : (ρ * c) % 14 < 14 := Nat.mod_lt _ (Nat.succ_pos 13)
  obtain ⟨q, hq⟩ := div_mod 14 (Nat.succ_pos 13) (ρ * c + 1) (ρ * c) (Nat.lt_succ_self _)
  generalize (ρ * c) % 14 = r at hr hq ⊢
  have e : ∀ j, ((ρ + 14 * j) * c) % (14 * p) = r + 14 * ((q + c * j) % p) := by
    intro j
    have e1 : (ρ + 14 * j) * c = r + 14 * (q + c * j) := by
      calc (ρ + 14 * j) * c = ρ * c + 14 * (c * j) := by lib_nat
        _ = (r + 14 * q) + 14 * (c * j) := by rw [hq]
        _ = _ := by lib_nat
    rw [e1, mod_split r _ p hp hr]
  rw [sumF_congr _ _ e p, sumF_lin, perm_sum p c q hp hx]

theorem coset_term (p ρ e j : Nat) (hp : 0 < p) :
    ((ρ + 14 * j) * (p * e)) % (14 * p) = p * ((ρ * e) % 14) := by
  have hr : (ρ * e) % 14 < 14 := Nat.mod_lt _ (Nat.succ_pos 13)
  obtain ⟨q, hq⟩ := div_mod 14 (Nat.succ_pos 13) (ρ * e + 1) (ρ * e) (Nat.lt_succ_self _)
  generalize (ρ * e) % 14 = r at hr hq ⊢
  have e1 : (ρ + 14 * j) * (p * e) = p * r + (q + j * e) * (14 * p) := by
    calc (ρ + 14 * j) * (p * e) = p * (ρ * e) + 14 * p * (j * e) := by lib_nat
      _ = p * (r + 14 * q) + 14 * p * (j * e) := by rw [hq]
      _ = _ := by lib_nat
  rw [e1, add_mul_mod' _ _ (Nat.mul_pos (Nat.succ_pos 13) hp)]
  exact mod_lt' _ _ (lt14 r p hr hp)

theorem omit_gen (p ρ j0 y c : Nat) (hp : 0 < p) (ht : ρ + 14 * j0 = p * y) :
    ((ρ + 14 * j0) * c) % (14 * p) = p * ((y * c) % 14) := by
  have hr : (y * c) % 14 < 14 := Nat.mod_lt _ (Nat.succ_pos 13)
  obtain ⟨q, hq⟩ := div_mod 14 (Nat.succ_pos 13) (y * c + 1) (y * c) (Nat.lt_succ_self _)
  generalize (y * c) % 14 = r at hr hq ⊢
  have e1 : (ρ + 14 * j0) * c = p * r + q * (14 * p) := by
    rw [ht]
    calc p * y * c = p * (y * c) := by lib_nat
      _ = p * (r + 14 * q) := by rw [hq]
      _ = _ := by lib_nat
  rw [e1, add_mul_mod' _ _ (Nat.mul_pos (Nat.succ_pos 13) hp)]
  exact mod_lt' _ _ (lt14 r p hr hp)

/-- the sum over t_j = ρ + 14j, j ≠ j₀ (the j₀ term set to 0) -/
def omitR (p ρ j0 c : Nat) : Nat :=
  sumF (fun j => if Nat.beq j j0 then 0 else ((ρ + 14 * j) * c) % (14 * p)) p

theorem omitR_add (p ρ j0 c : Nat) (hi : j0 < p) :
    omitR p ρ j0 c + ((ρ + 14 * j0) * c) % (14 * p) = sumF (fun j => ((ρ + 14 * j) * c) % (14 * p)) p := by
  have rep := sumF_replace (fun j => if Nat.beq j j0 then 0 else ((ρ + 14 * j) * c) % (14 * p))
    (fun j => ((ρ + 14 * j) * c) % (14 * p)) j0 (fun j hne => by
      have : Nat.beq j j0 = false := by
        cases e : Nat.beq j j0 with
        | false => rfl
        | true => exact absurd (Nat.eq_of_beq_eq_true e) hne
      show (if Nat.beq j j0 = true then 0 else _) = _
      rw [this]; rfl) p hi
  have rep' : omitR p ρ j0 c + ((ρ + 14 * j0) * c) % (14 * p)
      = sumF (fun j => ((ρ + 14 * j) * c) % (14 * p)) p
        + (if Nat.beq j0 j0 = true then 0 else ((ρ + 14 * j0) * c) % (14 * p)) := rep
  rw [FamBal.beq_refl' j0] at rep'
  exact rep'

/-- **Coset average of a unit element.** -/
theorem coset_omit (p ρ j0 y c : Nat) (hi : j0 < p) (ht : ρ + 14 * j0 = p * y) (hx : Nat.gcd c p = 1) :
    omitR p ρ j0 c + p * ((y * c) % 14) = p * ((ρ * c) % 14) + 14 * sumF (fun i => i) p := by
  have hp : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le j0) hi
  rw [← omit_gen p ρ j0 y c hp ht, omitR_add p ρ j0 c hi, coset_all p ρ c hp hx]

theorem sumF_const (C : Nat) : ∀ n, sumF (fun _ => C) n = n * C
  | 0 => by show 0 = 0 * C; lib_nat
  | n + 1 => by show sumF (fun _ => C) n + C = (n + 1) * C; rw [sumF_const C n]; lib_nat

/-- **Coset average of a multiple of p.** -/
theorem coset_omit_div (p ρ j0 e : Nat) (hi : j0 < p) :
    omitR p ρ j0 (p * e) + p * ((ρ * e) % 14) = p * (p * ((ρ * e) % 14)) := by
  have hp : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le j0) hi
  have h := omitR_add p ρ j0 (p * e) hi
  rw [coset_term p ρ e j0 hp, sumF_congr _ _ (fun j => coset_term p ρ e j hp) p, sumF_const] at h
  exact h

end CosetAvg

#print axioms CosetAvg.lt14
#print axioms CosetAvg.coset_all
#print axioms CosetAvg.coset_term
#print axioms CosetAvg.omit_gen
#print axioms CosetAvg.omitR_add
#print axioms CosetAvg.coset_omit
#print axioms CosetAvg.sumF_const
#print axioms CosetAvg.coset_omit_div
