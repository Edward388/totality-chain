/-
  lang/InertTower — T43, cycle 179: y² = x³ − x over every level L ≥ 1 of the tower at inert p ≡ 3 (mod 4).

    inert_tower    level L + 1 has order p^(2M), M = |level L| exponent, and −Σ χ(z³ − z) = 2(−p)^M
  (TowerPow3.good3_tower for the order, TowerTrace.iE for i, InertPow.inert_pow.)

  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.InertPow
import lang.TowerPow3

namespace InertTower

open FTAChain ZMod YMChain FiniteRecChain Frobenius GaussInt GaussFactor FieldTower

/-- **Inert tower: a(level L + 1) = 2(−p)^M with |level L + 1| = p^(2M).** -/
theorem inert_tower (j : Nat) (hpr : ∀ d, Dv d (2 * (2 * j) + 1 + 1 + 1) → d = 1 ∨ d = (2 * (2 * j) + 1 + 1 + 1)) (L : Nat) :
    ∃ N : Nat, Int.ofNat (2 * (TowerPow.tower2 (2 * j) hpr (L + 1)).F.h + 1) = ipow (Int.ofNat (2 * (2 * j) + 1 + 1 + 1)) (2 * (N + 1)) ∧
      -(sumK LibInt.intR (fun x => @FinField.chi _ (instDec (2 * j) (L + 1)) (TowerPow.tower2 (2 * j) hpr (L + 1)).F (@FinSign.f _ (instDec (2 * j) (L + 1)) (TowerPow.tower2 (2 * j) hpr (L + 1)).F x)) (TowerPow.tower2 (2 * j) hpr (L + 1)).F.els)
        = 2 * ipow (-Int.ofNat (2 * (2 * j) + 1 + 1 + 1)) (N + 1) := by
  match TowerPow3.good3_tower (2 * j) hpr L with
  | ⟨_, _, ⟨N, hN⟩⟩ =>
    have hq : Int.ofNat (2 * (TowerPow.tower2 (2 * j) hpr (L + 1)).F.h + 1) = ipow (Int.ofNat (2 * (2 * j) + 1 + 1 + 1)) (2 * (N + 1)) := by
      rw [show 2 * (N + 1) = (N + 1) + (N + 1) by lib_nat]
      exact @FinPow2.quad_size _ (instDec (2 * j) L) (TowerPow.tower2 (2 * j) hpr L).F (@TowerPow.pickNR _ (instDec (2 * j) L) (TowerPow.tower2 (2 * j) hpr L).F).1 (TowerPow.tower2 (2 * j) hpr L).j (TowerPow.tower2 (2 * j) hpr L).hj
        (@TowerPow.pickNR _ (instDec (2 * j) L) (TowerPow.tower2 (2 * j) hpr L).F).2.1 (@TowerPow.pickNR _ (instDec (2 * j) L) (TowerPow.tower2 (2 * j) hpr L).F).2.2 _ (N + 1) hN
    exact ⟨N, hq, @InertPow.inert_pow _ (instDec (2 * j) (L + 1)) j hpr (TowerPow.tower2 (2 * j) hpr (L + 1)).F (N + 1) hq (TowerTrace.keyT (2 * j) (L + 1))
      (TowerTrace.keyT_inj (2 * j) (L + 1))
      (@TowerTrace.iE _ (instDec (2 * j) L) (TowerPow.tower2 (2 * j) hpr L).F (@TowerPow.pickNR _ (instDec (2 * j) L) (TowerPow.tower2 (2 * j) hpr L).F).1)
      (@TowerTrace.iE_sq _ (instDec (2 * j) L) (TowerPow.tower2 (2 * j) hpr L).F (@TowerPow.pickNR _ (instDec (2 * j) L) (TowerPow.tower2 (2 * j) hpr L).F).1
        (@TowerPow.pickNR _ (instDec (2 * j) L) (TowerPow.tower2 (2 * j) hpr L).F).2.1 (@TowerPow.pickNR _ (instDec (2 * j) L) (TowerPow.tower2 (2 * j) hpr L).F).2.2)⟩

end InertTower

#print axioms InertTower.inert_tower
