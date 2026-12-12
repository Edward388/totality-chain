/-
  lang/Ap36i — T47, cycle 579: **36a at every inert prime p ≡ 2 (mod 3)**: [q^p]η(6z)⁴ = 0 = −Σ_x χ(x³ + 1) = a_p.

    no3            3a ≠ 3k + 1 in ℕ
    etaC36_inert   no (m, i) has 6E(m) + 3(i² + i) = p − 1 ≡ 1 (mod 3), so the coefficient vanishes
    psi_inert      Σ_x χ(x³ + 1) = 0 in ℤ (x ↦ x³ is a bijection, then y ↦ y + 1, then Σχ = 0)
    ap36_inert
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.Ap36
import lang.CMEisen

namespace Hecke36

open DetChain YMChain FiniteRecChain Hecke32 FTAChain

theorem no3 : ∀ k a, 3 * a ≠ 3 * k + 1
  | 0, 0, h => Nat.noConfusion h
  | 0, a + 1, h => Nat.noConfusion (Nat.succ.inj ((show 3 * a + 2 + 1 = 3 * (a + 1) by lib_nat).trans h))
  | _ + 1, 0, h => Nat.noConfusion h.symm
  | k + 1, a + 1, h => no3 k a (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj
      ((show 3 * a + 1 + 1 + 1 = 3 * (a + 1) by lib_nat).trans (h.trans (by lib_nat))))))

theorem etaC36_inert (m c : Nat) (hc : 2 * m + 1 + 1 + 1 + 1 = 3 * (c + 1)) : etaC36 (2 * m + 1 + 1 + 1) = 0 := by
  have hn : 2 * m + 1 + 1 + 1 < 2 * (2 * m + 1 + 1 + 1) + 1 :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans (Nat.le_add_right _ (2 * m + 3)) (Nat.le_of_eq (by lib_nat)))
  show Trunc.nth Z (2 * (2 * m + 1 + 1 + 1) + 1) _ (2 * m + 1 + 1 + 1) = 0
  rw [coef36 _ (2 * m + 1 + 1) hn]
  have hz : ∀ (mm i : Nat), delta Z (6 * (2 * QBinom.Ta (2 * (2 * (2 * m + 1 + 1 + 1) + 1)) mm + QBinom.Tb (2 * (2 * (2 * m + 1 + 1 + 1) + 1)) mm) + 3 * (i * i + i))
      (2 * m + 1 + 1) = Z.zero := fun mm i => by
    unfold delta
    apply ite_neg'
    intro h
    apply no3 c (2 * (2 * QBinom.Ta (2 * (2 * (2 * m + 1 + 1 + 1) + 1)) mm + QBinom.Tb (2 * (2 * (2 * m + 1 + 1 + 1) + 1)) mm) + (i * i + i))
    have h2 : 2 * m + 1 + 1 + 1 + 1 = 3 * c + 3 := hc.trans (by lib_nat)
    have h4 : 2 * m + 1 + 1 = 3 * c + 1 := Nat.succ.inj (Nat.succ.inj h2)
    exact ((by lib_nat : 3 * (2 * (2 * QBinom.Ta (2 * (2 * (2 * m + 1 + 1 + 1) + 1)) mm + QBinom.Tb (2 * (2 * (2 * m + 1 + 1 + 1) + 1)) mm) + (i * i + i)) =
      6 * (2 * QBinom.Ta (2 * (2 * (2 * m + 1 + 1 + 1) + 1)) mm + QBinom.Tb (2 * (2 * (2 * m + 1 + 1 + 1) + 1)) mm) + 3 * (i * i + i))).trans (h.trans h4)
  rw [sumK_ext Z _ (fun _ => Z.zero) (fun mm => by
    rw [sumK_ext Z _ (fun _ => Z.zero) (fun i => by rw [hz]; lib_ring), HeckePrime.zsumR Z]; lib_ring), HeckePrime.zsumR Z]
  rfl

theorem psi_inert (m c : Nat) (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1)
    (hc : 2 * m + 1 + 1 + 1 + 1 = 3 * (c + 1)) : CubicJacob.psi m (ZMod.ring (2 * m + 1 + 1)).one = 0 := by
  have he : 3 * (2 * c + 1) = 2 * (2 * m + 1 + 1) + 1 := by
    have : 2 * (2 * m + 1 + 1 + 1 + 1) = 2 * (3 * (c + 1)) := by rw [hc]
    exact Nat.succ.inj (Nat.succ.inj (Nat.succ.inj ((by lib_nat : 3 * (2 * c + 1) + 1 + 1 + 1 = 2 * (3 * (c + 1))).trans (this.symm.trans (by lib_nat)))))
  let K := ZMod.ring (2 * m + 1 + 1)
  have hc' := CMInert.complete_allZ (2 * m + 1 + 1) LibInt.intR
  have r1 := reindex LibInt.intR (CMInert.allZ (2 * m + 1 + 1) (2 * m + 1 + 1 + 1)) hc' (fun x => Frobenius.pw K x 3) (fun x => Frobenius.pw K x (2 * c + 1))
    (CMEisen.cube_inv (2 * m + 1) hpr (2 * c + 1) he) (CMEisen.inv_cube (2 * m + 1) hpr (2 * c + 1) he) (fun y => QChar.chi m (K.add y K.one))
  have r2 := reindex LibInt.intR (CMInert.allZ (2 * m + 1 + 1) (2 * m + 1 + 1 + 1)) hc' (fun x => K.add x K.one) (fun x => K.add x (K.neg K.one))
    (fun x => by show K.add (K.add x K.one) (K.neg K.one) = x; lib_ring) (fun y => by show K.add (K.add y (K.neg K.one)) K.one = y; lib_ring) (QChar.chi m)
  show sumK JacobMoment.Z (fun x => QChar.chi m (K.add (CubicJacob.cube m x) K.one)) (ConicSum.L m) = 0
  have ec : ∀ x, CubicJacob.cube m x = Frobenius.pw K x 3 := fun x => by
    show K.mul x (K.mul x x) = K.mul (K.mul (K.mul K.one x) x) x; lib_ring
  rw [sumK_ext _ _ (fun x => QChar.chi m (K.add (Frobenius.pw K x 3) K.one)) (fun x => by rw [ec])]
  show sumK LibInt.intR (fun x => (fun y => QChar.chi m (K.add y K.one)) (Frobenius.pw K x 3)) (CMInert.allZ (2 * m + 1 + 1) (2 * m + 1 + 1 + 1)) = 0
  rw [r1, r2]
  exact QChar.chi_sum m hpr

/-- **36a at every inert prime**: [q^p]η(6z)⁴ = −Σ_x χ(x³ + 1) (both 0). -/
theorem ap36_inert (m c : Nat) (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1)
    (hc : 2 * m + 1 + 1 + 1 + 1 = 3 * (c + 1)) :
    etaC36 (2 * m + 1 + 1 + 1) = -CubicJacob.psi m (ZMod.ring (2 * m + 1 + 1)).one := by
  rw [etaC36_inert m c hc, psi_inert m c hpr hc]; rfl

end Hecke36

#print axioms Hecke36.no3
#print axioms Hecke36.etaC36_inert
#print axioms Hecke36.psi_inert
#print axioms Hecke36.ap36_inert
