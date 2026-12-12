/-
  lang/TowerPow3 — T43, cycle 177: y² = x³ + 1 over every level of the tower 𝔽_{p^(2^L)}, p = 6t + 7.

    Good3, good3_quad, good3_tower    characteristic p, ker(ℤ → F) = pℤ, |F| = p^(N+1) at every level of TowerPow.tower2
    tower_pow3                        ψ(1) = −2 Re π^(N+1) at every level (FinPow3.fin_pow3)

  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.FinPow3
import lang.TowerPow

namespace TowerPow3

open FTAChain ZMod YMChain FiniteRecChain Frobenius GaussInt GaussFactor EisenFactor FieldTower
open LibRing (castZ castN)

def Good3 {R : Type} [DecidableEq R] (P : Nat) (F : FinField.FF R) : Prop :=
  nsm F.K P F.K.one = F.K.zero ∧ (∀ z : Int, castZ F.K z = F.K.zero → ∃ w, z = Int.ofNat P * w) ∧
  (∃ N, Int.ofNat (2 * F.h + 1) = ipow (Int.ofNat P) (N + 1))

theorem good3_quad {R : Type} [DecidableEq R] (P : Nat) (F : FinField.FF R) (y : R) (j : Nat) (hj : F.h = j + 1)
    (hy0 : y ≠ F.K.zero) (hy1 : Frobenius.pw F.K y F.h ≠ F.K.one) (hG : Good3 P F) :
    Good3 P (QuadExt.quadExt F y j hj hy0 hy1) := by
  match hG with
  | ⟨hc, hz, ⟨N, hN⟩⟩ =>
    exact ⟨FinPow2.quad_char F y j hj hy0 hy1 P hc, FinPow2.quad_cast F y j hj hy0 hy1 P hz,
      ⟨N + 1 + N, by rw [FinPow2.quad_size F y j hj hy0 hy1 _ (N + 1) hN]; rfl⟩⟩

theorem good3_tower (m : Nat) (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) :
    ∀ L, @Good3 _ (instDec m L) (2 * m + 1 + 1 + 1) (TowerPow.tower2 m hpr L).F
  | 0 => ⟨ZMod.char_p _, fun z h => HasseDavenport.castZ_zero_dvd _ z h, ⟨0, by
      show Int.ofNat (2 * (m + 1) + 1) = 1 * Int.ofNat (2 * m + 1 + 1 + 1)
      rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 by lib_nat]
      exact (show (1 : Int) * Int.ofNat (2 * m + 1 + 1 + 1) = Int.ofNat (2 * m + 1 + 1 + 1) by lib_int).symm⟩⟩
  | L + 1 => @good3_quad _ (instDec m L) (2 * m + 1 + 1 + 1) (TowerPow.tower2 m hpr L).F
      (@TowerPow.pickNR _ (instDec m L) (TowerPow.tower2 m hpr L).F).1 (TowerPow.tower2 m hpr L).j (TowerPow.tower2 m hpr L).hj
      (@TowerPow.pickNR _ (instDec m L) (TowerPow.tower2 m hpr L).F).2.1 (@TowerPow.pickNR _ (instDec m L) (TowerPow.tower2 m hpr L).F).2.2
      (good3_tower m hpr L)

/-- **y² = x³ + 1 at every level of the tower.** -/
theorem tower_pow3 (t : Nat) (hpr : ∀ d, Dv d (2 * (3 * t + 2) + 1 + 1 + 1) → d = 1 ∨ d = (2 * (3 * t + 2) + 1 + 1 + 1)) (L : Nat) :
    ∃ N : Nat, Int.ofNat (2 * (TowerPow.tower2 (3 * t + 2) hpr L).F.h + 1) = ipow (Int.ofNat (2 * (3 * t + 2) + 1 + 1 + 1)) (N + 1) ∧
      ∃ x y : Int, x * x + 3 * (y * y) = Int.ofNat (2 * (3 * t + 2) + 1 + 1 + 1) ∧ (∃ s, x = 3 * s + 1) ∧
        FinCubic.psi (FinField.ffp (3 * t + 2) hpr) (FinField.ffp (3 * t + 2) hpr).K.one = -2 * x ∧
        @FinCubic.psi _ (instDec (3 * t + 2) L) (TowerPow.tower2 (3 * t + 2) hpr L).F (TowerPow.tower2 (3 * t + 2) hpr L).F.K.one = -2 * (epow ⟨x, y⟩ (N + 1)).re := by
  match good3_tower (3 * t + 2) hpr L with
  | ⟨hc, hz, ⟨N, hN⟩⟩ => exact ⟨N, hN, @FinPow3.fin_pow3 _ (instDec (3 * t + 2) L) t hpr (TowerPow.tower2 (3 * t + 2) hpr L).F hc hz N hN⟩

end TowerPow3

#print axioms TowerPow3.Good3
#print axioms TowerPow3.good3_quad
#print axioms TowerPow3.good3_tower
#print axioms TowerPow3.tower_pow3
