/-
  lang/TowerZeta — T43, cycle 192: the zeta functions at every level of the tower 𝔽_{p^(2^L)}, both CM curves, every p.

    tower_zeta     y² = x³ − x, every odd p:  a(level L) = s_N(a_p, p), |level L| = p^N
    tower_zeta3    y² = x³ + 1, every p > 3:  the same with a_p = −ψ_p(1)
  (TowerPow3.good3_tower supplies characteristic, kernel and order; TowerTrace.keyT the key.)

  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.ZetaAll3
import lang.TowerPow3

namespace TowerZeta

open FTAChain ZMod YMChain FiniteRecChain Frobenius GaussInt GaussFactor FieldTower ZetaAll

theorem tower_zeta (m : Nat) (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = (2 * m + 1 + 1 + 1)) (L : Nat) :
    ∃ N : Nat, Int.ofNat (2 * (TowerPow.tower2 m hpr L).F.h + 1) = ipow (Int.ofNat (2 * m + 1 + 1 + 1)) (N + 1) ∧
      -(sumK LibInt.intR (fun x => @FinField.chi _ (instDec m L) (TowerPow.tower2 m hpr L).F (@FinSign.f _ (instDec m L) (TowerPow.tower2 m hpr L).F x)) (TowerPow.tower2 m hpr L).F.els)
        = s (-(sumK LibInt.intR (fun x => QChar.chi m (CMInert.cub (ring (2 * m + 1 + 1)) x)) (ConicSum.L m))) (Int.ofNat (2 * m + 1 + 1 + 1)) (N + 1) := by
  match TowerPow3.good3_tower m hpr L with
  | ⟨hc, hz, ⟨N, hN⟩⟩ =>
    exact ⟨N, hN, @ZetaAll.zeta_all _ (instDec m L) m hpr (TowerPow.tower2 m hpr L).F hc hz N hN (TowerTrace.keyT m L) (TowerTrace.keyT_inj m L)⟩

theorem tower_zeta3 (m : Nat) (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = (2 * m + 1 + 1 + 1)) (h3 : (2 * m + 1 + 1 + 1) ≠ 3) (L : Nat) :
    ∃ N : Nat, Int.ofNat (2 * (TowerPow.tower2 m hpr L).F.h + 1) = ipow (Int.ofNat (2 * m + 1 + 1 + 1)) (N + 1) ∧
      -(@FinCubic.psi _ (instDec m L) (TowerPow.tower2 m hpr L).F (TowerPow.tower2 m hpr L).F.K.one)
        = s (-(FinCubic.psi (FinField.ffp m hpr) (FinField.ffp m hpr).K.one)) (Int.ofNat (2 * m + 1 + 1 + 1)) (N + 1) := by
  match TowerPow3.good3_tower m hpr L with
  | ⟨hc, hz, ⟨N, hN⟩⟩ =>
    exact ⟨N, hN, @ZetaAll3.zeta_all3 _ (instDec m L) m hpr h3 (TowerPow.tower2 m hpr L).F hc hz N hN⟩

end TowerZeta

#print axioms TowerZeta.tower_zeta
#print axioms TowerZeta.tower_zeta3
