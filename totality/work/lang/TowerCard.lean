/-
  lang/TowerCard — T49 (residue fields of degree f > 1): **the field of level k of lang/FieldTower has order
  q^(2^k)**, q = 2m + 3. With lang/FFChar (q·1 = 0) and FinCyclic.split_pow_ff (ℓ | q^(2^k) − 1 gives an element of
  order ℓ) it is a residue field for every prime above q whose degree divides 2^k.
    pow_add', pow_sq     q^(a+b) = q^a·q^b, (q^a)^2 = q^(2a)
    tower_card           2h_k + 1 = q^(2^k)
  Lean 4 core only, proofs by hand (lib_nat), no axioms.
-/
import lang.FieldTower

namespace TowerCard

open FTAChain ZMod YMChain FinField FieldTower

theorem pow_add' (q a : Nat) : ∀ b, q ^ (a + b) = q ^ a * q ^ b
  | 0 => by
    show q ^ a = q ^ a * 1
    lib_nat
  | b + 1 => by
    show q ^ (a + b) * q = q ^ a * (q ^ b * q)
    rw [pow_add' q a b]
    lib_nat

theorem pow_sq (q a : Nat) : q ^ a * q ^ a = q ^ (2 * a) := by
  rw [show 2 * a = a + a by lib_nat, pow_add']

theorem step_card (m k : Nat) (L : Level m k) (h : 2 * L.F.h + 1 = (2 * m + 1 + 1 + 1) ^ (2 ^ k)) :
    2 * (match L with
      | ⟨F, j, hj⟩ =>
        match @step _ (instDec m k) F j hj with
        | ⟨G, hG⟩ => (⟨G, 2 * j * j + 6 * j + 3, hG⟩ : Level m (k + 1))).F.h + 1
      = (2 * m + 1 + 1 + 1) ^ (2 ^ (k + 1)) := by
  match L, h with
  | ⟨F, j, hj⟩, h =>
    show 2 * (match @step _ (instDec m k) F j hj with
        | ⟨G, hG⟩ => (⟨G, 2 * j * j + 6 * j + 3, hG⟩ : Level m (k + 1))).F.h + 1 = _
    generalize @step _ (instDec m k) F j hj = st
    match st with
    | ⟨G, hG⟩ =>
      show 2 * G.h + 1 = _
      have hF : 2 * F.h + 1 = 2 * (j + 1) + 1 := by rw [hj]
      rw [hG, order_sq, ← hF, h, pow_sq]
      show (2 * m + 1 + 1 + 1) ^ (2 * 2 ^ k) = (2 * m + 1 + 1 + 1) ^ (2 ^ k * 2)
      rw [show 2 * 2 ^ k = 2 ^ k * 2 by lib_nat]

/-- **|F_k| = q^(2^k)**. -/
theorem tower_card (m : Nat) (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) :
    ∀ k, 2 * (tower m hpr k).F.h + 1 = (2 * m + 1 + 1 + 1) ^ (2 ^ k)
  | 0 => by
    show 2 * (m + 1) + 1 = (2 * m + 1 + 1 + 1) ^ 1
    show 2 * (m + 1) + 1 = 1 * (2 * m + 1 + 1 + 1)
    lib_nat
  | k + 1 => step_card m k (tower m hpr k) (tower_card m hpr k)

end TowerCard

#print axioms TowerCard.pow_add'
#print axioms TowerCard.pow_sq
#print axioms TowerCard.step_card
#print axioms TowerCard.tower_card
