/-
  lib/ASU2.lean — T46 shared library (G2505, for agent3 (SU(2) fusion, character form) and agent1 (Sym^k)):
  the SU(2) characters χ_m(t) = V_m(t, 1) (χ_0 = 1, χ_1 = t, χ_{m+2} = t χ_{m+1} − χ_m; t = trace of the group element):
    chi           χ_m(t)
    cg_fusion     Clebsch–Gordan  χ_i χ_{i+r} = H t 1 i r = Σ_{l ≤ i} χ_{r + 2(i − l)}
    cg_step       χ_1 χ_{m+1} = χ_{m+2} + χ_m
    chi_two       χ_m(2) = m + 1           (dimension of the spin-m/2 representation)
    chi_negtwo    χ_m(−2) = (−1)^m (m + 1)
    chi_zero      χ_{m+4}(0) = χ_m(0),  χ_0..χ_3 at 0 = 1, 0, −1, 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AHeckeRel

namespace LibASU2
open LibInt LibAVPoly LibAWeil LibAHeckeRel

def chi (t : Int) (m : Nat) : Int := V t 1 m

/-- **Clebsch–Gordan for SU(2) characters.** -/
theorem cg_fusion (t : Int) (i r : Nat) : chi t i * chi t (i + r) = H t 1 i r := v_hecke t 1 i r

theorem cg_step (t : Int) (m : Nat) : chi t 1 * chi t (m + 1) = chi t (m + 2) + chi t m := by
  have h := v_prod t 1 0 m
  rw [show 0 + m + 2 = m + 2 by lib_nat] at h
  show V t 1 1 * V t 1 (m + 1) = V t 1 (m + 2) + V t 1 m
  rw [← h]
  show V t 1 1 * V t 1 (m + 1) = V t 1 1 * V t 1 (m + 1) - 1 * (1 * V t 1 m) + V t 1 m
  generalize V t 1 1 * V t 1 (m + 1) = A
  generalize V t 1 m = B
  lib_int

theorem chi_two_pair : ∀ m, chi 2 m = ((m + 1 : Nat) : Int) ∧ chi 2 (m + 1) = ((m + 2 : Nat) : Int)
  | 0 => ⟨rfl, rfl⟩
  | m + 1 => by
    obtain ⟨h0, h1⟩ := chi_two_pair m
    refine ⟨h1, ?_⟩
    show 2 * V 2 1 (m + 1) - 1 * V 2 1 m = ((m + 3 : Nat) : Int)
    have h0' : V 2 1 m = ((m + 1 : Nat) : Int) := h0
    have h1' : V 2 1 (m + 1) = ((m + 2 : Nat) : Int) := h1
    rw [h0', h1']
    show 2 * ((m : Int) + 2) - 1 * ((m : Int) + 1) = (m : Int) + 3
    lib_int

/-- **Dimension: χ_m(2) = m + 1.** -/
theorem chi_two (m : Nat) : chi 2 m = ((m + 1 : Nat) : Int) := (chi_two_pair m).1

def sgn : Nat → Int
  | 0 => 1
  | m + 1 => -sgn m

theorem chi_negtwo_pair : ∀ m, chi (-2) m = sgn m * ((m + 1 : Nat) : Int) ∧
    chi (-2) (m + 1) = sgn (m + 1) * ((m + 2 : Nat) : Int)
  | 0 => ⟨by show (1 : Int) = 1 * 1; lib_int, by show (-2 : Int) = -1 * 2; lib_int⟩
  | m + 1 => by
    obtain ⟨h0, h1⟩ := chi_negtwo_pair m
    refine ⟨h1, ?_⟩
    show -2 * V (-2) 1 (m + 1) - 1 * V (-2) 1 m = -(-sgn m) * ((m + 3 : Nat) : Int)
    have h0' : V (-2) 1 m = sgn m * ((m + 1 : Nat) : Int) := h0
    have h1' : V (-2) 1 (m + 1) = -sgn m * ((m + 2 : Nat) : Int) := h1
    rw [h0', h1']
    show -2 * (-sgn m * ((m : Int) + 2)) - 1 * (sgn m * ((m : Int) + 1)) = -(-sgn m) * ((m : Int) + 3)
    generalize sgn m = s
    lib_int

/-- **χ_m(−2) = (−1)^m (m + 1).** -/
theorem chi_negtwo (m : Nat) : chi (-2) m = sgn m * ((m + 1 : Nat) : Int) := (chi_negtwo_pair m).1

/-- **Period four at t = 0.** -/
theorem chi_zero (m : Nat) : chi 0 (m + 4) = chi 0 m := by
  show 0 * V 0 1 (m + 3) - 1 * V 0 1 (m + 2) = V 0 1 m
  have e : V 0 1 (m + 2) = 0 * V 0 1 (m + 1) - 1 * V 0 1 m := rfl
  rw [e]
  generalize V 0 1 (m + 3) = A
  generalize V 0 1 (m + 1) = B
  generalize V 0 1 m = C
  lib_int

theorem chi_zero_init : chi 0 0 = 1 ∧ chi 0 1 = 0 ∧ chi 0 2 = -1 ∧ chi 0 3 = 0 := by decide

end LibASU2

#print axioms LibASU2.cg_fusion
#print axioms LibASU2.cg_step
#print axioms LibASU2.chi_two
#print axioms LibASU2.chi_negtwo
#print axioms LibASU2.chi_zero
#print axioms LibASU2.chi_zero_init

#print axioms LibASU2.chi_two_pair
#print axioms LibASU2.chi_negtwo_pair
