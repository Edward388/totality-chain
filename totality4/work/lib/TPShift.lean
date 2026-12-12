/-
  lib/TPShift.lean — T46 shared library (G919a–b): in the truncated polynomial ring, multiplication by Xᶜ shifts coefficients by c, so Xᶜ cancels (in low degrees).

    coeff_mulX        coeff (A·X) (k+1) = coeff A k                 (k+1 ≤ N)
    coeff_mulXpow     coeff (A·Xᶜ) (k+c) = coeff A k                 (k+c ≤ N)
    cancel_Xpow       A·Xᶜ = B·Xᶜ ⇒ coeff A k = coeff B k  (k+c ≤ N)
  (Even in a truncated ring where q is not cancellable, with the variable q = X, q^c is removed by shifting coefficients — route (d) of the MacMahon form after LibQVander.)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TPChar

namespace LibTPShift
open DetChain LibRing LibNewton LibCvAlg LibTPoly LibTPChar

variable {R : Type} (K : CRing R) (N : Nat)

theorem coeff_mulX (A : TP R N) (k : Nat) (hk : k + 1 ≤ N) :
    coeff K N ((tpR K N).mul A (X K N)) (k + 1) = coeff K N A k := by
  rw [coeff_mul K N _ _ (k + 1) hk]
  show cv K (coeff K N A) (coeff K N (build N (sh K (dl K K.one)))) (k + 1) = _
  rw [cv_build_r K N _ _ (k + 1) hk, cv_sh_r, cv_dl_r]
  generalize coeff K N A k = a
  lib_ring

theorem coeff_mulXpow (A : TP R N) : ∀ c k, k + c ≤ N →
    coeff K N ((tpR K N).mul A (pw (tpR K N) (X K N) c)) (k + c) = coeff K N A k
  | 0, k, _ => by
    show coeff K N ((tpR K N).mul A (tpR K N).one) k = _
    rw [(tpR K N).mul_comm, (tpR K N).one_mul]
  | c + 1, k, hk => by
    show coeff K N ((tpR K N).mul A ((tpR K N).mul (pw (tpR K N) (X K N) c) (X K N))) (k + c + 1) = _
    rw [← (tpR K N).mul_assoc, coeff_mulX K N _ (k + c) hk]
    exact coeff_mulXpow A c k (Nat.le_of_succ_le hk)

/-- **Cancellation of Xᶜ.** -/
theorem cancel_Xpow (A B : TP R N) (c : Nat)
    (h : (tpR K N).mul A (pw (tpR K N) (X K N) c) = (tpR K N).mul B (pw (tpR K N) (X K N) c))
    (k : Nat) (hk : k + c ≤ N) : coeff K N A k = coeff K N B k := by
  rw [← coeff_mulXpow K N A c k hk, ← coeff_mulXpow K N B c k hk, h]

end LibTPShift

#print axioms LibTPShift.coeff_mulX
#print axioms LibTPShift.coeff_mulXpow
#print axioms LibTPShift.cancel_Xpow
