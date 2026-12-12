/-
  lang/GaussCritN — T49, cycle 606: the pieces of the n-th power residue criterion in E[C_p]:
    gt_mono0     (s ζ⁰ · u)(c) = s u(c)
    gauss_Gv     Σ_a ψ(a) ζ^a (GaussFrobN.gauss) = Gv ψ
    XG           (pζ⁰ − N) G_ψ = p G_ψ                      (Σψ = 0)
    gpow_n       G_ψ^n = Jpr_(n−2) ψ(ι(−1)) (pζ⁰ − N)       (ψ^(n−1) = ψ∘ι, the intermediate powers nontrivial)
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.GaussPowN
import lang.GaussFrobN

namespace CharSumGen

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob

variable {S : Type} (E : CRing S) (j : Nat)

theorem gt_mono0 (s : S) (u : V S (j + 1 + 1 + 1)) (c : Zp (j + 1 + 1)) :
    gt E (j + 1 + 1) (gmul E (j + 1 + 1) (mono E (j + 1 + 1) (ring (j + 1 + 1)).zero s) u) c = E.mul s (gt E (j + 1 + 1) u c) := by
  rw [gt_mul]
  have e : sumK E (fun a => E.mul (gt E (j + 1 + 1) (mono E (j + 1 + 1) (ring (j + 1 + 1)).zero s) a) (gt E (j + 1 + 1) u ((ring (j + 1 + 1)).add c ((ring (j + 1 + 1)).neg a)))) (L (j + 1 + 1)) =
      sumK E (fun a => E.mul (delta E a (ring (j + 1 + 1)).zero) (E.mul s (gt E (j + 1 + 1) u ((ring (j + 1 + 1)).add c ((ring (j + 1 + 1)).neg a))))) (L (j + 1 + 1)) :=
    sumK_ext E _ _ (fun a => by rw [gt_mono]; lib_ring) _
  rw [e, delta_sum, show sumK E (fun y => delta E y (ring (j + 1 + 1)).zero) (L (j + 1 + 1)) = E.one from CMInert.complete_allZ (j + 1 + 1) E _]
  show E.mul E.one (E.mul s (gt E (j + 1 + 1) u ((ring (j + 1 + 1)).add c ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).zero)))) = _
  rw [show (ring (j + 1 + 1)).add c ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).zero) = c by lib_ring]; lib_ring

theorem gauss_Gv (ψ : Zp (j + 1 + 1) → S) : gauss E (j + 1) ψ = Gv j ψ :=
  ext E (j + 1 + 1) _ _ (fun c => by
    unfold gauss Gv
    rw [gt_sum, gt_tb]
    have e : sumK E (fun a => gt E (j + 1 + 1) (mono E (j + 1 + 1) a (ψ a)) c) (L (j + 1 + 1)) = sumK E (fun a => E.mul (delta E a c) (ψ a)) (L (j + 1 + 1)) :=
      sumK_ext E _ _ (fun a => by rw [gt_mono, delta_symm, E.mul_comm]) _
    rw [e, delta_sum, show sumK E (fun y => delta E y c) (L (j + 1 + 1)) = E.one from CMInert.complete_allZ (j + 1 + 1) E _]; lib_ring)

theorem XG (ψ : Zp (j + 1 + 1) → S) (hs : sumK E ψ (LL j) = E.zero) :
    gmul E (j + 1 + 1) (Xv E j) (Gv j ψ) = gmul E (j + 1 + 1) (mono E (j + 1 + 1) (ring (j + 1 + 1)).zero (Pp E j)) (Gv j ψ) :=
  ext E (j + 1 + 1) _ _ (fun c => by
    rw [gt_mono0, gt_mul]
    have e : ∀ a, E.mul (gt E (j + 1 + 1) (Xv E j) a) (gt E (j + 1 + 1) (Gv j ψ) ((ring (j + 1 + 1)).add c ((ring (j + 1 + 1)).neg a))) =
        E.add (E.mul (delta E a (ring (j + 1 + 1)).zero) (E.mul (Pp E j) (ψ ((ring (j + 1 + 1)).add c ((ring (j + 1 + 1)).neg a)))))
          (E.neg (ψ ((ring (j + 1 + 1)).add c ((ring (j + 1 + 1)).neg a)))) := fun a => by
      rw [gt_X]; unfold Gv; rw [gt_tb]; lib_ring
    rw [sumK_ext E _ _ e, sumK_add, delta_sum, show sumK E (fun y => delta E y (ring (j + 1 + 1)).zero) (L (j + 1 + 1)) = E.one from CMInert.complete_allZ (j + 1 + 1) E _,
      CMInert.sum_neg_fun]
    have hre := reindex E (L (j + 1 + 1)) (CMInert.complete_allZ (j + 1 + 1) E) (fun a => (ring (j + 1 + 1)).add c ((ring (j + 1 + 1)).neg a))
      (fun a => (ring (j + 1 + 1)).add c ((ring (j + 1 + 1)).neg a)) (fun x => by lib_ring) (fun y => by lib_ring) ψ
    rw [hre, show sumK E ψ (L (j + 1 + 1)) = E.zero from hs]
    unfold Gv; rw [gt_tb]
    show E.add (E.mul E.one (E.mul (Pp E j) (ψ ((ring (j + 1 + 1)).add c ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).zero))))) (E.neg E.zero) = _
    rw [show (ring (j + 1 + 1)).add c ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).zero) = c by lib_ring]; lib_ring)

/-- **G_ψ^(k+2) = Jpr_k · ψ(ι(−1)) · (pζ⁰ − N)** when ψ^(k+1) = ψ∘ι. -/
theorem gpow_n (hpr : ∀ d, Dv d (j + 1 + 1 + 1) → d = 1 ∨ d = j + 1 + 1 + 1) (ψ : Zp (j + 1 + 1) → S)
    (hm : ∀ x y, ψ ((ring (j + 1 + 1)).mul x y) = E.mul (ψ x) (ψ y)) (h1 : ψ (ring (j + 1 + 1)).one = E.one)
    (h0 : ψ (ring (j + 1 + 1)).zero = E.zero) (hs : sumK E ψ (LL j) = E.zero) (k : Nat)
    (hnt : ∀ i, i < k → sumK E (fun a => pw E (ψ a) (i + 2)) (LL j) = E.zero) (hinv : ∀ x, pw E (ψ x) (k + 1) = ψ (iv j x)) :
    pw (gring E (j + 1 + 1)) (Gv j ψ) (k + 2) =
      gmul E (j + 1 + 1) (mono E (j + 1 + 1) (ring (j + 1 + 1)).zero (E.mul (jpr E j ψ k) (ψ (iv j ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one))))) (Xv E j) := by
  show gmul E (j + 1 + 1) (pw (gring E (j + 1 + 1)) (Gv j ψ) (k + 1)) (Gv j ψ) = _
  rw [gpow E j hpr ψ hm h0 k hnt]
  apply ext; intro c
  rw [gt_mono0, E.mul_assoc, ← gauss_norm E j hpr ψ hm h1 h0 hs c, gt_mul, gt_mul, mul_sumK]
  -- Σ_a Jpr ψ(ι a) ψ(c − a) = Jpr Σ_a ψ(a) ψ(ι(c − a))  (a ↦ c − a)
  have hre := reindex E (L (j + 1 + 1)) (CMInert.complete_allZ (j + 1 + 1) E) (fun a => (ring (j + 1 + 1)).add c ((ring (j + 1 + 1)).neg a))
    (fun a => (ring (j + 1 + 1)).add c ((ring (j + 1 + 1)).neg a)) (fun x => by lib_ring) (fun y => by lib_ring)
    (fun a => E.mul (E.mul (jpr E j ψ k) (pw E (ψ a) (k + 1))) (ψ ((ring (j + 1 + 1)).add c ((ring (j + 1 + 1)).neg a))))
  unfold Gv
  refine Eq.trans (sumK_ext E _ (fun a => E.mul (E.mul (jpr E j ψ k) (pw E (ψ a) (k + 1))) (ψ ((ring (j + 1 + 1)).add c ((ring (j + 1 + 1)).neg a)))) (fun a => ?_) _)
    (hre.symm.trans (sumK_ext E _ _ (fun x => ?_) _))
  · rw [gt_tb, gt_tb]
  · rw [gt_tb, gt_tb, hinv, show (ring (j + 1 + 1)).add c ((ring (j + 1 + 1)).neg ((ring (j + 1 + 1)).add c ((ring (j + 1 + 1)).neg x))) = x by lib_ring]
    lib_ring

end CharSumGen

#print axioms CharSumGen.gt_mono0
#print axioms CharSumGen.gauss_Gv
#print axioms CharSumGen.XG
#print axioms CharSumGen.gpow_n
