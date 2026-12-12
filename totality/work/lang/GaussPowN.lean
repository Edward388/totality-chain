/-
  lang/GaussPowN — T49, cycle 605: **powers of a Gauss sum through Jacobi sums**, for a character ψ of any order:
  if Σ_a ψ(a)^i = 0 for 2 ≤ i ≤ k + 1 (ψ^2, …, ψ^(k+1) nontrivial), then in E[C_p]
    G_ψ^(k+1) = Jpr_k · G_(ψ^(k+1)),   Jpr_k = ∏_{i=1}^{k} J(ψ^i, ψ)
  (coefficientwise: (G_ψ^(k+1))(c) = Jpr_k ψ(c)^(k+1)).
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.JacobiGauss

namespace CharSumGen

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob

variable {S : Type} (E : CRing S) (j : Nat)

def psp (ψ : Zp (j + 1 + 1) → S) (k : Nat) : Zp (j + 1 + 1) → S := fun x => pw E (ψ x) k

def jpr (ψ : Zp (j + 1 + 1) → S) : Nat → S
  | 0 => E.one
  | k + 1 => E.mul (jpr ψ k) (J2 E j (psp E j ψ (k + 1)) ψ)

theorem gpow (hpr : ∀ d, Dv d (j + 1 + 1 + 1) → d = 1 ∨ d = j + 1 + 1 + 1) (ψ : Zp (j + 1 + 1) → S)
    (hm : ∀ x y, ψ ((ring (j + 1 + 1)).mul x y) = E.mul (ψ x) (ψ y)) (h0 : ψ (ring (j + 1 + 1)).zero = E.zero) :
    ∀ k, (∀ i, i < k → sumK E (fun a => pw E (ψ a) (i + 2)) (LL j) = E.zero) →
      pw (gring E (j + 1 + 1)) (Gv j ψ) (k + 1) = Gv j (fun x => E.mul (jpr E j ψ k) (pw E (ψ x) (k + 1)))
  | 0, _ => ext E (j + 1 + 1) _ _ (fun c => by
      show gt E (j + 1 + 1) (gmul E (j + 1 + 1) (gone E (j + 1 + 1)) (Gv j ψ)) c = _
      rw [gt_mul]
      unfold Gv gone; rw [gt_tb]
      have e : sumK E (fun a => E.mul (gt E (j + 1 + 1) (tb (j + 1 + 1) (fun c => delta E c (ring (j + 1 + 1)).zero)) a)
          (gt E (j + 1 + 1) (tb (j + 1 + 1) ψ) ((ring (j + 1 + 1)).add c ((ring (j + 1 + 1)).neg a)))) (L (j + 1 + 1)) =
          sumK E (fun a => E.mul (delta E a (ring (j + 1 + 1)).zero) ((fun a => ψ ((ring (j + 1 + 1)).add c ((ring (j + 1 + 1)).neg a))) a)) (L (j + 1 + 1)) :=
        sumK_ext E _ _ (fun a => by rw [gt_tb, gt_tb]) _
      rw [e, delta_sum, show sumK E (fun y => delta E y (ring (j + 1 + 1)).zero) (L (j + 1 + 1)) = E.one from CMInert.complete_allZ (j + 1 + 1) E _]
      show E.mul E.one (ψ ((ring (j + 1 + 1)).add c ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).zero))) = E.mul E.one (E.mul E.one (ψ c))
      rw [show (ring (j + 1 + 1)).add c ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).zero) = c by lib_ring]; lib_ring)
  | k + 1, hnt => by
    show gmul E (j + 1 + 1) (pw (gring E (j + 1 + 1)) (Gv j ψ) (k + 1)) (Gv j ψ) = _
    rw [gpow hpr ψ hm h0 k (fun i hi => hnt i (Nat.lt_succ_of_lt hi))]
    apply ext; intro c
    have hjg := jacobi_gauss E j hpr (psp E j ψ (k + 1)) ψ (fun x y => by unfold psp; rw [hm]; exact Frobenius.pw_mul E _ _ _) hm
      (by show pw E (ψ (ring (j + 1 + 1)).zero) (k + 1) = E.zero; rw [h0]; exact GroupRingFrob.pw_zero_succ' E k)
      (by have := hnt k (Nat.lt_succ_self k)
          rw [show (k + 2) = (k + 1) + 1 from rfl] at this
          exact (sumK_ext E _ _ (fun a => rfl) _).trans this) c
    rw [gt_mul] at hjg ⊢
    unfold Gv at hjg ⊢
    rw [gt_tb]
    have e : ∀ a, E.mul (gt E (j + 1 + 1) (tb (j + 1 + 1) (fun x => E.mul (jpr E j ψ k) (pw E (ψ x) (k + 1)))) a)
        (gt E (j + 1 + 1) (tb (j + 1 + 1) ψ) ((ring (j + 1 + 1)).add c ((ring (j + 1 + 1)).neg a))) =
        E.mul (jpr E j ψ k) (E.mul (gt E (j + 1 + 1) (tb (j + 1 + 1) (psp E j ψ (k + 1))) a)
          (gt E (j + 1 + 1) (tb (j + 1 + 1) ψ) ((ring (j + 1 + 1)).add c ((ring (j + 1 + 1)).neg a)))) := fun a => by
      rw [gt_tb, gt_tb, gt_tb]; unfold psp; lib_ring
    rw [sumK_ext E _ _ e, ← mul_sumK, hjg]
    show _ = E.mul (E.mul (jpr E j ψ k) (J2 E j (psp E j ψ (k + 1)) ψ)) (E.mul (pw E (ψ c) (k + 1)) (ψ c))
    unfold psp; lib_ring

end CharSumGen

#print axioms CharSumGen.gpow
