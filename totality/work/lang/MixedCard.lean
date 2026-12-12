/-
  lang/MixedCard — T49 (residue fields of degree f > 1): **exact orders of the mixed tower**. The quadratic tower
  TowerPow.tower2 has order q^(2^L), and every cubic step of lang/MixedTower cubes the order, so the mixed tower
  carries a finite field of order exactly q^(2^(L+1)·3^b) (q = 2m + 3 prime, q not 0 mod 3).
    tower2_card      2h_L + 1 = q^(2^L)
    step3c           a cubic step keeps Good3' and gives 2h' + 1 = (2h + 1)^3
    pow_cube         q^(AB)·(q^(AB)·q^(AB)) = q^(A(3B))
    mixed_card       ∃ G on C m L b, Good3' q G and 2h + 1 = q^(2^(L+1)·3^b)
  Lean 4 core only, proofs by hand (lib_nat, lib_int), no axioms.
-/
import lang.MixedTower
import lang.TowerCard

namespace MixedCard

open FTAChain ZMod YMChain FiniteRecChain Frobenius GaussInt GaussFactor FieldTower TowerPow3 MixedTower
open LibRing (castZ castN)

/-- **|tower2_L| = q^(2^L)**. -/
theorem tower2_card (m : Nat) (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) :
    ∀ L, 2 * (TowerPow.tower2 m hpr L).F.h + 1 = (2 * m + 1 + 1 + 1) ^ (2 ^ L)
  | 0 => by
    rw [(TowerPow.tower2 m hpr 0).hj]
    show 2 * (m + 1) + 1 = 1 * (2 * m + 1 + 1 + 1)
    lib_nat
  | L + 1 => by
    rw [(TowerPow.tower2 m hpr (L + 1)).hj]
    show 2 * ((2 * (TowerPow.tower2 m hpr L).j * (TowerPow.tower2 m hpr L).j + 6 * (TowerPow.tower2 m hpr L).j + 3) + 1) + 1
      = (2 * m + 1 + 1 + 1) ^ (2 ^ (L + 1))
    rw [order_sq, ← (TowerPow.tower2 m hpr L).hj, tower2_card m hpr L, TowerCard.pow_sq]
    show (2 * m + 1 + 1 + 1) ^ (2 * 2 ^ L) = (2 * m + 1 + 1 + 1) ^ (2 ^ L * 2)
    rw [show 2 * 2 ^ L = 2 ^ L * 2 by lib_nat]

/-- A cubic step with its order. -/
theorem step3c {R : Type} [DecidableEq R] (j : Nat) (hpr : ∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1)
    (F : FinField.FF R) (hG : Good3' (j + 1 + 1) F) :
    ∃ G : FinField.FF (R × R × R), Good3' (j + 1 + 1) G ∧
      2 * G.h + 1 = (2 * F.h + 1) * ((2 * F.h + 1) * (2 * F.h + 1)) := by
  match hG with
  | ⟨⟨hc, hz, ⟨N, hN⟩⟩, ⟨m, hm⟩⟩ =>
    have hq : FrobIter.npow (j + 1 + 1) (N + 1) = 2 * F.h + 1 :=
      Int.ofNat.inj ((FrobIter.npow_int _ _).trans hN.symm)
    match GenCubicExt.cubic_ext F j hpr hc (N + 1) hq m hm with
    | ⟨G, hs, hgc, hgz⟩ =>
      refine ⟨G, ⟨⟨hgc, fun z h => hz z (hgz z h), ⟨N + 1 + (N + 1) + N, ?_⟩⟩, ⟨9 * m * m * m + 9 * m * m + 3 * m, ?_⟩⟩, hs⟩
      · rw [show N + 1 + (N + 1) + N + 1 = (N + 1) * 3 by lib_nat, CubicTower.ipow_mul, ← hN, hs]
        show Int.ofNat (2 * F.h + 1) * (Int.ofNat (2 * F.h + 1) * Int.ofNat (2 * F.h + 1)) = 1 * Int.ofNat (2 * F.h + 1) * Int.ofNat (2 * F.h + 1) * Int.ofNat (2 * F.h + 1)
        lib_int
      · have e : 2 * G.h + 1 = (3 * m + 1) * ((3 * m + 1) * (3 * m + 1)) := by rw [hs, hm]
        apply FermatUnique.add_cancel 1
        rw [Nat.add_comm 1 (2 * G.h), e]; lib_nat

theorem pow_cube (q A B : Nat) : q ^ (A * B) * (q ^ (A * B) * q ^ (A * B)) = q ^ (A * (B * 3)) := by
  rw [show A * (B * 3) = A * B + (A * B + A * B) by lib_nat, TowerCard.pow_add', TowerCard.pow_add']

/-- **The mixed tower has order q^(2^(L+1)·3^b)**. -/
theorem mixed_card (m : Nat) (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = (2 * m + 1 + 1 + 1))
    (h3 : (∃ t, m = 3 * t + 1) ∨ (∃ t, m = 3 * t + 2)) (L : Nat) :
    ∀ b, ∃ G : @FinField.FF (C m L b) (instDecC m L b), @Good3' _ (instDecC m L b) (2 * m + 1 + 1 + 1) G ∧
      2 * G.h + 1 = (2 * m + 1 + 1 + 1) ^ (2 ^ (L + 1) * 3 ^ b)
  | 0 => by
    refine ⟨(TowerPow.tower2 m hpr (L + 1)).F, ⟨good3_tower m hpr (L + 1), level_mod3 m hpr h3 L⟩, ?_⟩
    rw [tower2_card m hpr (L + 1)]
    show (2 * m + 1 + 1 + 1) ^ (2 ^ (L + 1)) = (2 * m + 1 + 1 + 1) ^ (2 ^ (L + 1) * 1)
    rw [show 2 ^ (L + 1) * 1 = 2 ^ (L + 1) by lib_nat]
  | b + 1 => by
    match mixed_card m hpr h3 L b with
    | ⟨G, hG, hc⟩ =>
      match @step3c _ (instDecC m L b) (2 * m + 1) hpr G hG with
      | ⟨G', hG', hc'⟩ =>
        refine ⟨G', hG', ?_⟩
        rw [hc', hc]
        exact pow_cube (2 * m + 1 + 1 + 1) (2 ^ (L + 1)) (3 ^ b)

end MixedCard

#print axioms MixedCard.tower2_card
#print axioms MixedCard.step3c
#print axioms MixedCard.pow_cube
#print axioms MixedCard.mixed_card
