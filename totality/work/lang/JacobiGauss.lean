/-
  lang/JacobiGauss — T49, cycle 604: **G_χ G_λ = J(χ, λ) G_χλ** for multiplicative χ, λ : 𝔽_p → E with χλ nontrivial
  (Σ_a χ(a)λ(a) = 0) and χ(0) = 0 (coefficientwise in E[C_p]); J(χ, λ) = Σ_t χ(t) λ(1 − t).
  Iterated with GaussNormN this expresses G_ψ^n through the Jacobi sums J(ψ, ψ^k): the order-n part of n-th power reciprocity.
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.GaussNormN

namespace CharSumGen

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob

variable {S : Type} (E : CRing S) (j : Nat)

def J2 (χ μ : Zp (j + 1 + 1) → S) : S :=
  sumK E (fun t => E.mul (χ t) (μ ((ring (j + 1 + 1)).add (ring (j + 1 + 1)).one ((ring (j + 1 + 1)).neg t)))) (LL j)

theorem jacobi_gauss (hpr : ∀ d, Dv d (j + 1 + 1 + 1) → d = 1 ∨ d = j + 1 + 1 + 1) (χ μ : Zp (j + 1 + 1) → S)
    (hm : ∀ x y, χ ((ring (j + 1 + 1)).mul x y) = E.mul (χ x) (χ y)) (hm' : ∀ x y, μ ((ring (j + 1 + 1)).mul x y) = E.mul (μ x) (μ y))
    (h0 : χ (ring (j + 1 + 1)).zero = E.zero) (hs : sumK E (fun a => E.mul (χ a) (μ a)) (LL j) = E.zero) (c : Zp (j + 1 + 1)) :
    gt E (j + 1 + 1) (gmul E (j + 1 + 1) (Gv j χ) (Gv j μ)) c = E.mul (J2 E j χ μ) (E.mul (χ c) (μ c)) := by
  rw [gt_mul]
  have e1 : sumK E (fun a => E.mul (gt E (j + 1 + 1) (Gv j χ) a) (gt E (j + 1 + 1) (Gv j μ) ((ring (j + 1 + 1)).add c ((ring (j + 1 + 1)).neg a)))) (GroupRing.L (j + 1 + 1))
      = sumK E (fun a => E.mul (χ a) (μ ((ring (j + 1 + 1)).add c ((ring (j + 1 + 1)).neg a)))) (LL j) :=
    sumK_ext E _ _ (fun a => by unfold Gv; rw [gt_tb, gt_tb]) _
  rw [e1]
  by_cases hc : c = (ring (j + 1 + 1)).zero
  · rw [hc, h0]
    have e2 : ∀ a, E.mul (χ a) (μ ((ring (j + 1 + 1)).add (ring (j + 1 + 1)).zero ((ring (j + 1 + 1)).neg a))) =
        E.mul (μ ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one)) (E.mul (χ a) (μ a)) := fun a => by
      rw [show (ring (j + 1 + 1)).add (ring (j + 1 + 1)).zero ((ring (j + 1 + 1)).neg a) = (ring (j + 1 + 1)).mul ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one) a by lib_ring, hm']
      lib_ring
    rw [sumK_ext E _ _ e2, ← mul_sumK, hs]; lib_ring
  · rw [← sum_scale E j hpr _ c hc]
    unfold J2; rw [sumK_mul]
    apply sumK_ext; intro t
    rw [show (ring (j + 1 + 1)).add c ((ring (j + 1 + 1)).neg ((ring (j + 1 + 1)).mul c t)) =
      (ring (j + 1 + 1)).mul c ((ring (j + 1 + 1)).add (ring (j + 1 + 1)).one ((ring (j + 1 + 1)).neg t)) by lib_ring, hm, hm']
    lib_ring

end CharSumGen

#print axioms CharSumGen.jacobi_gauss
