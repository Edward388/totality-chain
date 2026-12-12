/-
  lang/FibreZero — T51 / G4 (b1) at all n, (pp2) step (h4)(i): **if M ∤ nf(a, b) then pM ∤ nf(a + Ms, b + Mt)**,
  nf(a, b) = a² + ab + 3b² + 1, M = m + 1:
    shift_md    nf(a + Ms, b + Mt) ≡ nf(a, b) (mod M)        (lang/NfShift)
    fibre_zero  md m (nf a b) ≠ 0, M' + 1 = (m + 1) k ⇒ md M' (nf(a + Ms, b + Mt)) ≠ 0
  Lean 4 core only, proofs by hand (lib_nat), no axioms.
-/
import lang.NfShift
import lang.ZMod

namespace FibreZero

open FTAChain ZMod

theorem shift_md (m a b s t : Nat) :
    md m ((a + (m + 1) * s) * (a + (m + 1) * s) + (a + (m + 1) * s) * (b + (m + 1) * t)
      + 3 * ((b + (m + 1) * t) * (b + (m + 1) * t)) + 1)
    = md m (a * a + a * b + 3 * (b * b) + 1) := by
  rw [NfShift.nf_shift a b s t (m + 1)]
  rw [show (a * a + a * b + 3 * (b * b) + 1) + (m + 1) * (s * (2 * a + b) + t * (a + 6 * b))
        + (m + 1) * (m + 1) * (s * s + s * t + 3 * (t * t))
      = (a * a + a * b + 3 * (b * b) + 1)
        + ((s * (2 * a + b) + t * (a + 6 * b)) + (m + 1) * (s * s + s * t + 3 * (t * t))) * (m + 1) by lib_nat]
  exact md_add_mul m _ _

theorem fibre_zero (m M' k a b s t : Nat) (hM : M' + 1 = (m + 1) * k)
    (h : md m (a * a + a * b + 3 * (b * b) + 1) ≠ 0) :
    md M' ((a + (m + 1) * s) * (a + (m + 1) * s) + (a + (m + 1) * s) * (b + (m + 1) * t)
      + 3 * ((b + (m + 1) * t) * (b + (m + 1) * t)) + 1) ≠ 0 := by
  intro h0
  have hd := md_zero_dv M' _ h0
  have hd2 : Dv (m + 1) _ := dv_trans (m + 1) (M' + 1) _ ⟨k, by rw [hM]; lib_nat⟩ hd
  exact h ((shift_md m a b s t).symm.trans (dv_md_zero m _ hd2))

end FibreZero

#print axioms FibreZero.shift_md
#print axioms FibreZero.fibre_zero
