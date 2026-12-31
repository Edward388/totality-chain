/-
  lib/SqFactor.lean — T46 shared library, cycle 224: quadratic residuosity of prime factors — q ∣ x² + c ⇒ (−c / q) = 1  (legB form).

    legB_of_md        x² ≡ a (mod q) ⇒ QRChain.legB q a = true
    legB_of_dvd       q ∣ x² + c ⇒ QRChain.legB q ((q − 1) c) = true        ((q − 1)c ≡ −c)
    legB_of_dvd_sub   q ∣ x² − a form (x² = a + q t) ⇒ legB q a = true
  (InfTemplate's (iii) "prime factors are allowed residues" via legB: LegMul, LegNegOne, QRSym/QRAnti plug in here.)
  Lean 4 core only, no axioms.
-/
import lib.LegMul

namespace LibSqFactor
open LibMod LibFTAB

theorem legB_of_md {m' x a : Nat} (h : md (m' + 1) (x * x) = md (m' + 1) a) : QRChain.legB (m' + 1) a = true :=
  (QRChain.legB_iff m' a).2 ⟨x, by rw [rem_eq_md, rem_eq_md]; exact h⟩

theorem legB_of_dvd {m' x c : Nat} (h : m' + 1 ∣ x * x + c) : QRChain.legB (m' + 1) (m' * c) = true := by
  apply legB_of_md (x := x)
  have hp : 0 < m' + 1 := Nat.succ_le_succ (Nat.zero_le m')
  obtain ⟨t, ht⟩ := h
  have e : x * x + (m' + 1) * c = m' * c + (m' + 1) * t := by
    rw [show x * x + (m' + 1) * c = (x * x + c) + m' * c by lib_nat, ht]; lib_nat
  rw [← md_add_mul hp (x * x) c, e, md_add_mul hp]

theorem legB_of_dvd_sub {m' x a t : Nat} (h : x * x = a + (m' + 1) * t) : QRChain.legB (m' + 1) a = true :=
  legB_of_md (x := x) (by rw [h, md_add_mul (Nat.succ_le_succ (Nat.zero_le m'))])

example : QRChain.legB 13 (12 * 1) = true := legB_of_dvd (m' := 12) (x := 5) ⟨2, rfl⟩

end LibSqFactor

#print axioms LibSqFactor.legB_of_dvd
#print axioms LibSqFactor.legB_of_dvd_sub

#print axioms LibSqFactor.legB_of_md
