/-
  lang/LiftDv — T51 / G4 (b1) at all n, (pp2) step (r4) of the Hensel count: **modulo p M with p | M, the shifted value
  M X + M² Y is 0 exactly when p | X**:
    lift_dv   p | M ⇒ (p M | M X + M M Y ⇔ p | X)      (p = j + 2, M = m + 1)
  With lang/NfShift (X = T + s u + t v, nf = M T) this turns the fibre count into the linear count lang/LinCount.
  Lean 4 core only, proofs by hand (lib_nat), no axioms.
-/
import FTAChain
import lib.Semi

namespace LiftDv

open FTAChain

theorem lift_dv (j m X Y : Nat) (hpM : Dv (j + 1 + 1) (m + 1)) :
    (Dv ((j + 1 + 1) * (m + 1)) ((m + 1) * X + (m + 1) * (m + 1) * Y) → Dv (j + 1 + 1) X) ∧
    (Dv (j + 1 + 1) X → Dv ((j + 1 + 1) * (m + 1)) ((m + 1) * X + (m + 1) * (m + 1) * Y)) := by
  obtain ⟨c, hc⟩ := hpM
  have e : (m + 1) * (m + 1) * Y = c * Y * ((j + 1 + 1) * (m + 1)) := by
    have e1 : (m + 1) * (m + 1) * Y = (m + 1) * (c * (j + 1 + 1)) * Y := by rw [← hc]
    rw [e1]
    lib_nat
  have hY : Dv ((j + 1 + 1) * (m + 1)) ((m + 1) * (m + 1) * Y) := ⟨c * Y, e⟩
  refine ⟨fun h => ?_, fun hX => ?_⟩
  · have h' : Dv ((j + 1 + 1) * (m + 1)) ((m + 1) * (m + 1) * Y + (m + 1) * X) := by
      rw [nadd_comm ((m + 1) * (m + 1) * Y) ((m + 1) * X)]; exact h
    obtain ⟨q, hq⟩ := dv_sub ((j + 1 + 1) * m + (j + 1)) _ _ hY h'
    have hq' : (m + 1) * X = (m + 1) * (q * (j + 1 + 1)) := by
      rw [hq]; lib_nat
    exact ⟨q, Nat.eq_of_mul_eq_mul_left (Nat.succ_pos m) hq'⟩
  · obtain ⟨q, hq⟩ := hX
    exact ⟨q + c * Y, by rw [hq, e]; lib_nat⟩

end LiftDv

#print axioms LiftDv.lift_dv
