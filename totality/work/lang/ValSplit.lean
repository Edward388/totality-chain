/-
  lang/ValSplit — the ℓ-part of a positive integer (LGL P2d-0, T4, Tr23f-3e: the discriminant constant D = ℓ^δ w of
  the factor Bézout identities). For ℓ ≥ 2 and 0 < n there are δ, w with
      n = ℓ^δ w     and     ℓ ∤ w                                                               (val_split)
  by repeated division, deciding divisibility with FTAChain.dv_dec (structural recursion on a fuel bound). For a
  prime ℓ (every divisor is 1 or ℓ) such a w has an inverse modulo ℓ: a w + b ℓ = 1 with integers a, b (unit_mod,
  from lib/Gcd).
    quot_lt, split_fuel, val_split, unit_mod
  Lean 4 core plus FTAChain and lib/Gcd; proofs by hand (lib_nat), no axioms.
-/
import FTAChain
import lib.Gcd

namespace ValSplit

open FTAChain (Dv dv_dec)

/-- n = q (l′ + 2) with 0 < n gives q < n. -/
theorem quot_lt (l' n q : Nat) (hn : 0 < n) (hq : n = q * (l' + 1 + 1)) : 0 < q ∧ q < n := by
  cases q with
  | zero =>
    rw [hq, Nat.zero_mul] at hn
    exact absurd hn (Nat.lt_irrefl 0)
  | succ q =>
    refine ⟨Nat.succ_pos q, ?_⟩
    have e : q * (l' + 1 + 1) + l' + 1 + 1 = (q + 1) * (l' + 1 + 1) := by lib_nat
    rw [hq, ← e]
    show q + 1 + 1 ≤ q * (l' + 1 + 1) + l' + 1 + 1
    have e2 : q * (l' + 1 + 1) + l' = q + (q * l' + q + l') := by lib_nat
    apply Nat.succ_le_succ
    apply Nat.succ_le_succ
    rw [e2]
    exact Nat.le_add_right q _

theorem split_fuel (l' : Nat) : ∀ f n, 0 < n → n ≤ f →
    Exists fun d : Nat => Exists fun w : Nat => n = (l' + 1 + 1) ^ d * w ∧ (Dv (l' + 1 + 1) w → False)
  | 0, n, hn, hf => absurd (Nat.lt_of_lt_of_le hn hf) (Nat.lt_irrefl 0)
  | f + 1, n, hn, hf => by
    cases dv_dec (l' + 1) n with
    | inr hnd => exact ⟨0, n, (Nat.one_mul n).symm, hnd⟩
    | inl hd =>
      obtain ⟨q, hq⟩ := hd
      have hlt := quot_lt l' n q hn hq
      obtain ⟨d, w, hw, hnd⟩ := split_fuel l' f q hlt.1 (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt.2 hf))
      refine ⟨d + 1, w, ?_, hnd⟩
      rw [hq, hw, Nat.pow_succ]
      generalize (l' + 1 + 1) ^ d = P
      lib_nat

/-- **n = ℓ^δ w with ℓ ∤ w.** -/
theorem val_split (l' n : Nat) (hn : 0 < n) :
    Exists fun d : Nat => Exists fun w : Nat => n = (l' + 1 + 1) ^ d * w ∧ (Dv (l' + 1 + 1) w → False) :=
  split_fuel l' n n hn (Nat.le_refl n)

/-- **a number prime to a prime ℓ is a unit modulo ℓ.** -/
theorem unit_mod (l w : Nat) (hp : ∀ d, d ∣ l → d = 1 ∨ d = l) (hw : Dv l w → False) :
    Exists fun a : Int => Exists fun b : Int => a * Int.ofNat w + b * Int.ofNat l = 1 := by
  apply LibGcd.coprime_bezout
  intro d hdw hdl
  cases hp d hdl with
  | inl h => exact h
  | inr h =>
    exfalso
    rw [h] at hdw
    obtain ⟨k, hk⟩ := hdw
    exact hw ⟨k, hk.trans (FTAChain.nmul_comm l k)⟩

end ValSplit

#print axioms ValSplit.quot_lt
#print axioms ValSplit.split_fuel
#print axioms ValSplit.val_split
#print axioms ValSplit.unit_mod
