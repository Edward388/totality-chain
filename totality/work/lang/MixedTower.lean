/-
  lang/MixedTower — T43, cycle 194: fields of order p^(3^b · 2^(L+1)) for every p > 3, L and b, all satisfying Good3.

    C m L b          the carrier: level L + 1 of the tower, then b cubic steps
    good3_mod3       Good3 with 3 | 2h passes through a cubic step, and 3 | 2h' again (q³ ≡ 1 mod 3)
    mixed            ∃ G : FF (C m L b), Good3 P G
  So ZetaAll3 (y² = x³ + 1) holds over fields of every order p^(3^b·2^(L+1)).

  Lean 4 core only, proofs by hand (lib_int, lib_nat), no axioms.
-/
import lang.CubicTower

namespace MixedTower

open FTAChain ZMod YMChain FiniteRecChain Frobenius GaussInt GaussFactor FieldTower TowerPow3
open LibRing (castZ castN)

def C (m L : Nat) : Nat → Type
  | 0 => T m (L + 1)
  | b + 1 => C m L b × C m L b × C m L b

instance instDecC (m L : Nat) : ∀ b, DecidableEq (C m L b)
  | 0 => instDec m (L + 1)
  | b + 1 => @instDecidableEqProd _ _ (instDecC m L b) (@instDecidableEqProd _ _ (instDecC m L b) (instDecC m L b))

/-- Good3 together with 3 | 2h. -/
def Good3' {R : Type} [DecidableEq R] (P : Nat) (F : FinField.FF R) : Prop := Good3 P F ∧ ∃ m, 2 * F.h = 3 * m

theorem step3 {R : Type} [DecidableEq R] (j : Nat) (hpr : ∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (F : FinField.FF R)
    (hG : Good3' (j + 1 + 1) F) : ∃ G : FinField.FF (R × R × R), Good3' (j + 1 + 1) G := by
  match hG with
  | ⟨⟨hc, hz, ⟨N, hN⟩⟩, ⟨m, hm⟩⟩ =>
    have hq : FrobIter.npow (j + 1 + 1) (N + 1) = 2 * F.h + 1 :=
      Int.ofNat.inj ((FrobIter.npow_int _ _).trans hN.symm)
    match GenCubicExt.cubic_ext F j hpr hc (N + 1) hq m hm with
    | ⟨G, hs, hgc, hgz⟩ =>
      refine ⟨G, ⟨hgc, fun z h => hz z (hgz z h), ⟨N + 1 + (N + 1) + N, ?_⟩⟩, ⟨9 * m * m * m + 9 * m * m + 3 * m, ?_⟩⟩
      · rw [show N + 1 + (N + 1) + N + 1 = (N + 1) * 3 by lib_nat, CubicTower.ipow_mul, ← hN, hs]
        show Int.ofNat (2 * F.h + 1) * (Int.ofNat (2 * F.h + 1) * Int.ofNat (2 * F.h + 1)) = 1 * Int.ofNat (2 * F.h + 1) * Int.ofNat (2 * F.h + 1) * Int.ofNat (2 * F.h + 1)
        lib_int
      · have e : 2 * G.h + 1 = (3 * m + 1) * ((3 * m + 1) * (3 * m + 1)) := by rw [hs, hm]
        apply FermatUnique.add_cancel 1
        rw [Nat.add_comm 1 (2 * G.h), e]; lib_nat

theorem level_mod3 (m : Nat) (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = (2 * m + 1 + 1 + 1)) (h3 : (∃ t, m = 3 * t + 1) ∨ (∃ t, m = 3 * t + 2)) (L : Nat) :
    ∃ q, 2 * (TowerPow.tower2 m hpr (L + 1)).F.h = 3 * q := by
  match good3_tower m hpr L, CubicTower.P2_mod3 m h3 with
  | ⟨_, _, ⟨N, hN⟩⟩, ⟨e, he⟩ =>
    have hq : Int.ofNat (2 * (TowerPow.tower2 m hpr (L + 1)).F.h + 1) = ipow (Int.ofNat (2 * m + 1 + 1 + 1)) (2 * (N + 1)) := by
      rw [show 2 * (N + 1) = (N + 1) + (N + 1) by lib_nat]
      exact @FinPow2.quad_size _ (instDec m L) (TowerPow.tower2 m hpr L).F (@TowerPow.pickNR _ (instDec m L) (TowerPow.tower2 m hpr L).F).1 (TowerPow.tower2 m hpr L).j (TowerPow.tower2 m hpr L).hj
        (@TowerPow.pickNR _ (instDec m L) (TowerPow.tower2 m hpr L).F).2.1 (@TowerPow.pickNR _ (instDec m L) (TowerPow.tower2 m hpr L).F).2.2 _ (N + 1) hN
    match InertPow3.one_mod3_pow _ e he (N + 1) with
    | ⟨f, hf⟩ =>
      rw [← InertPow3.ipow_two, ← hq] at hf
      have e2 : Int.ofNat (2 * (TowerPow.tower2 m hpr (L + 1)).F.h) = 3 * f := by
        have h1 : Int.ofNat (2 * (TowerPow.tower2 m hpr (L + 1)).F.h) + 1 = 3 * f + 1 := hf
        rw [show Int.ofNat (2 * (TowerPow.tower2 m hpr (L + 1)).F.h) = (Int.ofNat (2 * (TowerPow.tower2 m hpr (L + 1)).F.h) + 1) + -1 by lib_int, h1]; lib_int
      match EisenUnique.nat_of_three _ f e2 with
      | ⟨q, hq'⟩ => exact ⟨q, by rw [hq']; lib_nat⟩

theorem mixed (m : Nat) (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = (2 * m + 1 + 1 + 1)) (h3 : (∃ t, m = 3 * t + 1) ∨ (∃ t, m = 3 * t + 2)) (L : Nat) :
    ∀ b, ∃ G : @FinField.FF (C m L b) (instDecC m L b), @Good3' _ (instDecC m L b) (2 * m + 1 + 1 + 1) G
  | 0 => by
    exact ⟨(TowerPow.tower2 m hpr (L + 1)).F, good3_tower m hpr (L + 1), level_mod3 m hpr h3 L⟩
  | b + 1 => by
    match mixed m hpr h3 L b with
    | ⟨G, hG⟩ => exact @step3 _ (instDecC m L b) (2 * m + 1) hpr G hG

end MixedTower

#print axioms MixedTower.C
#print axioms MixedTower.Good3'
#print axioms MixedTower.step3
#print axioms MixedTower.level_mod3
#print axioms MixedTower.mixed
#print axioms MixedTower.instDecC
