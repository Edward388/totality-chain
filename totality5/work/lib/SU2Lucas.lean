/-
  lib/SU2Lucas.lean — T46 shared library, cycle 666: bridge between SU(2)/GL2 characters and Lucas sequences.

    chi_U     χ_n(t, d) = U_{n+1}(t, d)      (LibSU2Char.chi ↔ LibLucasSeq.U)
    chi_dvd   ∃ W, χ_{(a+1)b + a} = χ_a · W     (character version of U_m ∣ U_{mk}: χ_a ∣ χ_{(a+1)(b+1)−1})
    chi_V     χ_{n+1} − d·U_n = V_{n+1}   (U_n = χ_{n−1}; power-sum version)
  Lean 4 core only, no axioms.
-/
import lib.LucasMore
import lib.SU2Char

namespace LibSU2Lucas
open DetChain LibRing LibLucasSeq

variable {R : Type} (K : CRing R) (t d : R)

theorem chi_U (n : Nat) : LibSU2Char.chi K t d n = U K t d (n + 1) := by
  have hX : Rec K t d (LibSU2Char.chi K t d) := fun n => LibSU2Char.chi_rec K t d n
  have hY : Rec K t d (fun n => U K t d (n + 1)) := fun n => rec_U K t d (n + 1)
  exact uniq K t d _ _ hX hY rfl (by show K.add (K.mul t K.one) (K.neg (K.mul d K.zero)) = K.add (K.mul t K.one) (K.neg (K.mul d K.zero)); rfl) n

/-- **Character divisibility:** χ_a ∣ χ_{(a+1)(b+1)−1}. -/
theorem chi_dvd (a b : Nat) : ∃ W, LibSU2Char.chi K t d ((a + 1) * b + a) = K.mul (LibSU2Char.chi K t d a) W := by
  obtain ⟨W, hW⟩ := LibLucasDiv.U_dvd K t d (a + 1) (b + 1)
  exact ⟨W, by rw [chi_U, chi_U]; exact hW⟩

/-- **Power sum:** χ_{n+1} − dχ_{n−1} = V_{n+1} (n + 1 ≥ 1). -/
theorem chi_V (n : Nat) : sub K (LibSU2Char.chi K t d (n + 1)) (K.mul d (U K t d n)) = V K t d (n + 1) := by
  rw [chi_U, LibLucasSeq.V_U, rec_U K t d n]
  generalize U K t d (n + 1) = a; generalize U K t d n = b; lib_ring

end LibSU2Lucas

#print axioms LibSU2Lucas.chi_U
#print axioms LibSU2Lucas.chi_dvd
#print axioms LibSU2Lucas.chi_V
