/-
  lang/Even32 — T47, cycle 586: **the even coefficients of η(4z)²η(8z)² vanish**: [q^(2n)] = 0 for every n
  (a primary a + bi has a odd, b even, so its norm is odd; hence c_(2n) = 0). With Mult32/Rec32 the eigenvalue of T_2 is 0.
  Lean 4 core only, proofs by hand (lib_int, lib_ring), no axioms.
-/
import lang.Mult32

namespace Hecke32

open DetChain YMChain FiniteRecChain HeckeMult GaussEuclid GaussUnique GaussInt

theorem not_pd_even (n : Nat) (z : Int × Int) : ¬ PD (2 * n) z := fun h => by
  obtain ⟨w, c', ha, hb⟩ := HeckePrime.odd_a z.1 z.2 h.2
  have hn : z.1 * z.1 + z.2 * z.2 = Int.ofNat (2 * n) := h.1
  rw [ha, hb] at hn
  exact int_odd_ne_even (2 * w * w + 2 * w + 2 * c' * c') (Int.ofNat n) (by
    calc 2 * (2 * w * w + 2 * w + 2 * c' * c') + 1 = (2 * w + 1) * (2 * w + 1) + 2 * c' * (2 * c') := by lib_int
      _ = 2 * Int.ofNat n := by rw [hn]; rfl)

theorem c_even (n : Nat) : c (2 * n) = (Cyclo4.cyc4 Z).zero := by
  show sumK (Cyclo4.cyc4 Z) (fun z => (Cyclo4.cyc4 Z).mul (I (2 * n) z) z) (box (2 * n)) = _
  rw [sumK_ext (Cyclo4.cyc4 Z) _ (fun _ => (Cyclo4.cyc4 Z).zero) (fun z => by
    rw [I_neg _ z (not_pd_even n z)]; exact zero_mul' _ z)]
  exact HeckePrime.zsumR _ _

theorem etaC_even (n : Nat) : etaC (2 * n) = 0 := by
  rw [etaC_c, c_even]; rfl

end Hecke32

#print axioms Hecke32.not_pd_even
#print axioms Hecke32.c_even
#print axioms Hecke32.etaC_even
