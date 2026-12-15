/-
  lang/RootShift — the moduli of the root tests shifted past the root bound (LGL P2d-0, T4, K7c, MG9d-3c-3h, toward
  the roots of the layer polynomial in Tower.galois). With ℓ = l′ + 2 and (d+1)^k = c′ + 1 (lang/HSplitE.pow_form),
  the shifted moduli P K + 2 = pm2 l′ (c′ + K) + 2 = ℓ^(c′+K+1) (lang/RootDichM.pm2_eq) satisfy both divisibility
  hypotheses of lang/RootIdx.pick_idx_int:
      P K + 2 | P (K+1) + 2                                                                      (hP_shift)
      ℓ^((d+1)^k) | P K + 2 for every K                                                          (hc_shift)
  using a^(n+K) = a^n a^K (pw_split, structural on K).
    pw_split, hP_shift, hc_shift
  Lean 4 core plus lang/RootDichM, lib/Semi (lib_nat); proofs by hand, no axioms.
-/
import lang.RootDichM
import lib.Semi

namespace RootShift

open RootDichM (pm2 pm2_eq pm2_step)

/-- a^(n + K) = a^n a^K. -/
theorem pw_split (a n : Nat) : ∀ K : Nat, a ^ (n + K) = a ^ n * a ^ K
  | 0 => by
    show a ^ n = a ^ n * 1
    generalize a ^ n = A
    lib_nat
  | K + 1 => by
    show a ^ (n + K) * a = a ^ n * (a ^ K * a)
    rw [pw_split a n K]
    generalize a ^ n = A
    generalize a ^ K = B
    lib_nat

/-- **consecutive shifted moduli divide each other.** -/
theorem hP_shift (j c' K : Nat) : Exists fun c : Nat => pm2 j (c' + (K + 1)) + 1 + 1 = (pm2 j (c' + K) + 1 + 1) * c :=
  pm2_step j (c' + K)

/-- **the shifted moduli are multiples of ℓ^((d+1)^k).** -/
theorem hc_shift (l' d k : Nat) :
    Exists fun c' : Nat => ∀ K, Exists fun c : Nat => pm2 l' (c' + K) + 1 + 1 = (l' + 2) ^ ((d + 1) ^ k) * c := by
  obtain ⟨c', hc'⟩ := HSplitE.pow_form d k
  refine ⟨c', fun K => ⟨(l' + 2) ^ K, ?_⟩⟩
  rw [pm2_eq, hc']
  show (l' + 2) ^ (c' + K) * (l' + 2) = (l' + 2) ^ c' * (l' + 2) * (l' + 2) ^ K
  rw [pw_split (l' + 2) c' K]
  generalize (l' + 2) ^ c' = A
  generalize (l' + 2) ^ K = B
  lib_nat

end RootShift

#print axioms RootShift.pw_split
#print axioms RootShift.hP_shift
#print axioms RootShift.hc_shift
