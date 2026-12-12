/-
  lang/Euc5Arc — T49 (general α at ℓ = 5, step 3): **five points in an interval of length L**: with
  u_i + d_i = L (u_i, d_i ≥ 0) and s = Σu_i, 20Σu_i² ≤ 20Ls ≤ 25L² + 4s², i.e. 4(5Σu_i² − s²) ≤ 25L²
  (u_i² ≤ L u_i and (5L − 2s)² ≥ 0), all as natural-number identities with witnesses.
    sq_le, amgm, arc_bound
  Lean 4 core only, proofs by hand (lib_nat), no axioms.
-/
import lib.Semi

namespace Euc5Arc

theorem sq_le (u d L : Nat) (h : u + d = L) : u * u + u * d = L * u := by
  rw [← h]; lib_nat

theorem amgm (L s : Nat) : 20 * (L * s) ≤ 25 * (L * L) + 4 * (s * s) :=
  match Nat.le_total (2 * s) (5 * L) with
  | Or.inl h =>
    match Nat.le.dest h with
    | ⟨k, hk⟩ => by
      have e : 25 * (L * L) + 4 * (s * s) = 20 * (L * s) + k * k := by
        have h5 : 5 * L = 2 * s + k := hk.symm
        have e1 : 25 * (L * L) = (5 * L) * (5 * L) := by lib_nat
        have e2 : 20 * (L * s) = 2 * (5 * L) * (2 * s) := by lib_nat
        rw [e1, e2, h5]; lib_nat
      rw [e]; exact Nat.le_add_right _ _
  | Or.inr h =>
    match Nat.le.dest h with
    | ⟨k, hk⟩ => by
      have e : 25 * (L * L) + 4 * (s * s) = 20 * (L * s) + k * k := by
        have h2 : 2 * s = 5 * L + k := hk.symm
        have e1 : 4 * (s * s) = (2 * s) * (2 * s) := by lib_nat
        have e2 : 20 * (L * s) = 2 * (5 * L) * (2 * s) := by lib_nat
        rw [e1, e2, h2]; lib_nat
      rw [e]; exact Nat.le_add_right _ _

/-- **4(5Σu² − s²) ≤ 25L²**, as 20Σu² ≤ 25L² + 4s². -/
theorem arc_bound (L u1 u2 u3 u4 u5 d1 d2 d3 d4 d5 : Nat) (h1 : u1 + d1 = L) (h2 : u2 + d2 = L) (h3 : u3 + d3 = L)
    (h4 : u4 + d4 = L) (h5 : u5 + d5 = L) :
    20 * (u1 * u1 + u2 * u2 + u3 * u3 + u4 * u4 + u5 * u5)
      ≤ 25 * (L * L) + 4 * ((u1 + u2 + u3 + u4 + u5) * (u1 + u2 + u3 + u4 + u5)) := by
  have e : 20 * (u1 * u1 + u2 * u2 + u3 * u3 + u4 * u4 + u5 * u5) + 20 * (u1 * d1 + u2 * d2 + u3 * d3 + u4 * d4 + u5 * d5)
      = 20 * (L * (u1 + u2 + u3 + u4 + u5)) := by
    have k1 := sq_le u1 d1 L h1
    have k2 := sq_le u2 d2 L h2
    have k3 := sq_le u3 d3 L h3
    have k4 := sq_le u4 d4 L h4
    have k5 := sq_le u5 d5 L h5
    calc 20 * (u1 * u1 + u2 * u2 + u3 * u3 + u4 * u4 + u5 * u5) + 20 * (u1 * d1 + u2 * d2 + u3 * d3 + u4 * d4 + u5 * d5)
        = 20 * ((u1 * u1 + u1 * d1) + (u2 * u2 + u2 * d2) + (u3 * u3 + u3 * d3) + (u4 * u4 + u4 * d4) + (u5 * u5 + u5 * d5)) := by
          lib_nat
      _ = 20 * (L * u1 + L * u2 + L * u3 + L * u4 + L * u5) := by rw [k1, k2, k3, k4, k5]
      _ = 20 * (L * (u1 + u2 + u3 + u4 + u5)) := by lib_nat
  exact Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq e)) (amgm L _)

end Euc5Arc

#print axioms Euc5Arc.sq_le
#print axioms Euc5Arc.amgm
#print axioms Euc5Arc.arc_bound
