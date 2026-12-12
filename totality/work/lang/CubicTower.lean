/-
  lang/CubicTower — T43, cycle 193: Good3 passes to cubic extensions; fields of order p^(3·2^(L+1)) for every p > 3.

    good3_cubic     Good3 P F, 3 | 2h_F ⇒ some G (order |F|³) is Good3 P        (GenCubicExt.cubic_ext)
    q_mod3          q = p^(2n) ⇒ 3 | q − 1  (p ≠ 3 prime)
    cubic_level     for every level L + 1 of the tower: a field of order p^(3·2^(L+1)) satisfying Good3
  So ZetaAll/ZetaAll3 hold over fields of order p^(3·2^(L+1)) as well.

  Lean 4 core only, proofs by hand (lib_int, lib_nat), no axioms.
-/
import lang.TowerZeta
import lang.GenCubicExt

namespace CubicTower

open FTAChain ZMod YMChain FiniteRecChain Frobenius GaussInt GaussFactor FieldTower TowerPow3
open LibRing (castZ castN)

variable {R : Type} [DecidableEq R]

theorem ipow_mul (P : Int) (a : Nat) : ∀ b, ipow P (a * b) = ipow (ipow P a) b
  | 0 => rfl
  | b + 1 => by
    show ipow P (a * b + a) = ipow (ipow P a) b * ipow P a
    rw [FinPow2.ipow_add, ipow_mul P a b]

theorem good3_cubic (j : Nat) (hpr : ∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (F : FinField.FF R)
    (hG : Good3 (j + 1 + 1) F) (m : Nat) (hm : 2 * F.h = 3 * m) :
    ∃ G : FinField.FF (R × R × R), Good3 (j + 1 + 1) G := by
  match hG with
  | ⟨hc, hz, ⟨N, hN⟩⟩ =>
    have hq : FrobIter.npow (j + 1 + 1) (N + 1) = 2 * F.h + 1 :=
      Int.ofNat.inj ((FrobIter.npow_int _ _).trans hN.symm)
    match GenCubicExt.cubic_ext F j hpr hc (N + 1) hq m hm with
    | ⟨G, hs, hgc, hgz⟩ =>
      refine ⟨G, hgc, fun z h => hz z (hgz z h), ⟨N + 1 + (N + 1) + N, ?_⟩⟩
      rw [show N + 1 + (N + 1) + N + 1 = (N + 1) * 3 by lib_nat, ipow_mul, ← hN, hs]
      show Int.ofNat (2 * F.h + 1) * (Int.ofNat (2 * F.h + 1) * Int.ofNat (2 * F.h + 1)) = 1 * Int.ofNat (2 * F.h + 1) * Int.ofNat (2 * F.h + 1) * Int.ofNat (2 * F.h + 1)
      lib_int

theorem P2_mod3 (m : Nat) (h3 : (∃ t, m = 3 * t + 1) ∨ (∃ t, m = 3 * t + 2)) :
    ∃ e : Int, Int.ofNat (2 * m + 1 + 1 + 1) * Int.ofNat (2 * m + 1 + 1 + 1) = 3 * e + 1 := by
  cases h3 with
  | inl h => match h with
    | ⟨t, ht⟩ => exact ⟨Int.ofNat (12 * t * t + 20 * t + 8), by
        subst ht; show Int.ofNat (_ * _) = Int.ofNat (3 * (12 * t * t + 20 * t + 8) + 1); exact congrArg Int.ofNat (by lib_nat)⟩
  | inr h => match h with
    | ⟨t, ht⟩ => exact ⟨Int.ofNat (12 * t * t + 28 * t + 16), by
        subst ht; show Int.ofNat (_ * _) = Int.ofNat (3 * (12 * t * t + 28 * t + 16) + 1); exact congrArg Int.ofNat (by lib_nat)⟩

/-- **A cubic extension of every level L + 1 of the tower (p > 3): a Good3 field of order p^(3·2^(L+1)).** -/
theorem cubic_level (m : Nat) (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = (2 * m + 1 + 1 + 1)) (h3 : (∃ t, m = 3 * t + 1) ∨ (∃ t, m = 3 * t + 2))
    (L : Nat) : ∃ G : FinField.FF (T m (L + 1) × T m (L + 1) × T m (L + 1)), @Good3 _ inferInstance (2 * m + 1 + 1 + 1) G := by
  match good3_tower m hpr L, P2_mod3 m h3 with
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
      | ⟨q, hq'⟩ =>
        exact @good3_cubic _ (instDec m (L + 1)) (2 * m + 1) hpr (TowerPow.tower2 m hpr (L + 1)).F (good3_tower m hpr (L + 1)) q (by rw [hq']; lib_nat)

end CubicTower

#print axioms CubicTower.ipow_mul
#print axioms CubicTower.good3_cubic
#print axioms CubicTower.P2_mod3
#print axioms CubicTower.cubic_level
