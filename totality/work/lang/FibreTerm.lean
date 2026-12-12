/-
  lang/FibreTerm — T51 / G4 (b1) at all n, (pp2) step (h4)(ii): **on a fibre over a root mod M, the condition
  pM | nf(a + Ms, b + Mt) is linear in (s, t)**: with nf(a, b) = a² + ab + 3b² + 1 = M T, p | M, M' + 1 = pM,
    term_iff   md M' (nf(a + Ms, b + Mt)) = 0  ↔  md (p − 1) (T + s(2a + b) + t(a + 6b)) = 0
  (lang/NfShift expansion, lang/LiftDv: the M² term dies modulo pM).
  Lean 4 core only, proofs by hand (lib_nat), no axioms.
-/
import lang.NfShift
import lang.LiftDv
import lang.ZMod

namespace FibreTerm

open FTAChain ZMod

theorem term_iff (j m M' a b s t T : Nat) (hM : M' + 1 = (j + 1 + 1) * (m + 1)) (hpM : Dv (j + 1 + 1) (m + 1))
    (hT : a * a + a * b + 3 * (b * b) + 1 = (m + 1) * T) :
    md M' ((a + (m + 1) * s) * (a + (m + 1) * s) + (a + (m + 1) * s) * (b + (m + 1) * t)
      + 3 * ((b + (m + 1) * t) * (b + (m + 1) * t)) + 1) = 0
    ↔ md (j + 1) (T + (s * (2 * a + b) + t * (a + 6 * b))) = 0 := by
  have e : (a + (m + 1) * s) * (a + (m + 1) * s) + (a + (m + 1) * s) * (b + (m + 1) * t)
      + 3 * ((b + (m + 1) * t) * (b + (m + 1) * t)) + 1
      = (m + 1) * (T + (s * (2 * a + b) + t * (a + 6 * b))) + (m + 1) * (m + 1) * (s * s + s * t + 3 * (t * t)) := by
    rw [NfShift.nf_shift a b s t (m + 1), hT]; lib_nat
  rw [e]
  have L := LiftDv.lift_dv j m (T + (s * (2 * a + b) + t * (a + 6 * b))) (s * s + s * t + 3 * (t * t)) hpM
  constructor
  · intro h
    have hd := md_zero_dv M' _ h
    rw [hM] at hd
    exact dv_md_zero (j + 1) _ (L.1 hd)
  · intro h
    have hd := L.2 (md_zero_dv (j + 1) _ h)
    rw [← hM] at hd
    exact dv_md_zero M' _ hd

end FibreTerm

#print axioms FibreTerm.term_iff
