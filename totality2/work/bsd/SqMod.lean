/-
  bsd/SqMod.lean — T39 (goal G289e-6e): "T is a square modulo p" as an integer statement, closed under products.
    SqM p T           ∃ S, p ∣ T − S²
    sqm_sq            m² is a square mod p
    sqm_mul           SqM p T₁ ∧ SqM p T₂ ⇒ SqM p (T₁T₂)
    sqm_congr         T = T′ ⇒ (SqM p T ⇒ SqM p T′)
    sqm_add           SqM p T ⇒ SqM p (T + p·k)
  Lean 4 core plus lib/Gcd (IDv, idv_lin).
-/
import lib.Gcd

namespace SqMod
open LibGcd LibInt

def SqM (p T : Int) : Prop := ∃ S : Int, IDv p (T - S * S)

theorem sqm_sq (p m : Int) : SqM p (m * m) := ⟨m, ⟨0, by lib_int⟩⟩

theorem sqm_mul {p T1 T2 : Int} (h1 : SqM p T1) (h2 : SqM p T2) : SqM p (T1 * T2) := by
  obtain ⟨S1, c1, e1⟩ := h1
  obtain ⟨S2, c2, e2⟩ := h2
  refine ⟨S1 * S2, T1 * c2 + S2 * S2 * c1, ?_⟩
  have e : T1 * T2 - S1 * S2 * (S1 * S2) = T1 * (T2 - S2 * S2) + S2 * S2 * (T1 - S1 * S1) := by lib_int
  rw [e, e1, e2]; lib_int

theorem sqm_congr {p T T' : Int} (e : T = T') (h : SqM p T) : SqM p T' := e ▸ h

/-- adding a multiple of p keeps the square class -/
theorem sqm_add {p T k : Int} (h : SqM p T) : SqM p (T + p * k) := by
  obtain ⟨S, c, e⟩ := h
  refine ⟨S, c + k, ?_⟩
  have e2 : T + p * k - S * S = (T - S * S) + p * k := by lib_int
  rw [e2, e]; lib_int

end SqMod

#print axioms SqMod.sqm_sq
#print axioms SqMod.sqm_mul
#print axioms SqMod.sqm_congr
#print axioms SqMod.sqm_add
