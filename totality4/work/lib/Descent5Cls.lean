/-
  lib/Descent5Cls.lean — T46 shared library (G2133): the 4-coverings of the n = 5 example of lib/Descent5,
  h₁ = −s² + sr + r², h₂ = s² + 4sr − r² (Res = −25), classified.  By Descent4.descent4 (d = 1) a primitive point has
  |h₁(s, r)| = G·X², |h₂(s, r)| = G·Y² with G ∣ 25 and h₁h₂ > 0, i.e. h₁ = σG·X², h₂ = σG·Y², σ = ±1, G ∈ {1, 5, 25}.
    pt_p1, pt_p5, pt_m1, pt_m5   the four classes σG ∈ {1, 5, −1, −5} have integer points (s, r primitive)
    tab25                         residue table mod 25: h₁(x, y) ≡ 0 ⇒ 5 ∣ x, y
    no25                          G = 25 is impossible: 25 ∤ h₁(s, r) for primitive (s, r)  (LocalTern.local_obs)
  Lean 4 core only, no axioms.
-/
import lib.LocalTern
import lib.ResBound

namespace LibDescent5Cls
open LibGcd LibResBound LibLocalTern

theorem pt_p1 : g (-1) 1 1 (-17) (-65) = 1 * (71 * 71) ∧ g 1 4 (-1) (-17) (-65) = 1 * (22 * 22) := ⟨rfl, rfl⟩

theorem pt_p5 : g (-1) 1 1 (-89) (-58) = 5 * (11 * 11) ∧ g 1 4 (-1) (-89) (-58) = 5 * (71 * 71) := ⟨rfl, rfl⟩

theorem pt_m1 : g (-1) 1 1 (-65) 17 = -1 * (71 * 71) ∧ g 1 4 (-1) (-65) 17 = -1 * (22 * 22) := ⟨rfl, rfl⟩

theorem pt_m5 : g (-1) 1 1 (-58) 89 = -5 * (11 * 11) ∧ g 1 4 (-1) (-58) 89 = -5 * (71 * 71) := ⟨rfl, rfl⟩

/-- the four points are primitive (explicit Bezout coefficients) -/
theorem prim : (-23 : Int) * (-17) + 6 * (-65) = 1 ∧ (-15 : Int) * (-89) + 23 * (-58) = 1 ∧
    (6 : Int) * (-65) + 23 * 17 = 1 ∧ (23 : Int) * (-58) + 15 * 89 = 1 := ⟨rfl, rfl, rfl, rfl⟩

theorem tab25 : tabT 25 5 24 1 1 0 = true := by decide

/-- **G = 25 is impossible.** -/
theorem no25 (s r u v W : Int) (huv : u * s + v * r = 1) (h : IDv (25 : Int) (g (-1) 1 1 s r)) : False := by
  have e : IDv ((25 : Nat) : Int) ((-1) * (s * s) + 1 * (s * r) + 1 * (r * r) + 0 * (W * W)) := by
    obtain ⟨c, hc⟩ := h
    exact ⟨c, by unfold g at hc; show _ = (25 : Int) * c; rw [← hc]; lib_int⟩
  obtain ⟨h1, h2⟩ := local_obs (m := 25) (q := 5) (by decide) (by decide) ⟨5, rfl⟩ tab25
    (A' := -1) (B' := 1) (C' := 1) (D' := 0) ⟨-1, rfl⟩ ⟨0, rfl⟩ ⟨0, rfl⟩ ⟨0, rfl⟩ e
  exact prim_contra (q := 5) (by decide) huv h1 h2

end LibDescent5Cls

#print axioms LibDescent5Cls.pt_p1
#print axioms LibDescent5Cls.pt_p5
#print axioms LibDescent5Cls.pt_m1
#print axioms LibDescent5Cls.pt_m5
#print axioms LibDescent5Cls.prim
#print axioms LibDescent5Cls.tab25
#print axioms LibDescent5Cls.no25
