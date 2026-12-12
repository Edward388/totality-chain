/-
  lang/EvalZero — T49 (O3') (v4): **φ_z(A·σ_(−1)B) = 0 in ℤ/p^k when the valuations add up to k**:
  φ_z(A) = P^a U, φ_z(σ_(−1)B) = P^b U', a + b = k, P^k = 0 ⇒ φ_z(A·σ_(−1)B) = 0
  (CycEis.phz_mul, ValArith). With a = ℓ − 1 − c (ValC5) and b = c − 1 (bbar_val_test) this is hypothesis hW of StickCond.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.ValArith
import lang.StickBB
import lang.CycEis

namespace EvalZero

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing

theorem eval_zero {S : Type} (E : CRing S) (m : Nat) (z : S) (hz : pw E z (m + 1) = E.one)
    (A B : V Int (m + 1)) (P U U' : S) (a b k : Nat)
    (hA : CycEis.phz E m z A = E.mul (pw E P a) U) (hB : CycEis.phz E m z (StickBB.J m B) = E.mul (pw E P b) U')
    (hk : a + b = k) (hP : pw E P k = E.zero) :
    CycEis.phz E m z (gmul LibInt.intR m A (StickBB.J m B)) = E.zero := by
  show CycEis.phz E m z ((gring LibInt.intR m).mul A (StickBB.J m B)) = E.zero
  rw [CycEis.phz_mul E m z hz, hA, hB, ValArith.val_mul, hk]
  exact ValArith.val_zero E P _ k k hP (Nat.le_refl k)

end EvalZero

#print axioms EvalZero.eval_zero
