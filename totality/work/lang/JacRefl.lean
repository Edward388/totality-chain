/-
  lang/JacRefl — T49, cycle 757: **the reflection formula for Jacobi sums** over 𝔽_p, for multiplicative ψ, φ : 𝔽_p → E (any
  commutative ring E), ψ(1) = φ(1) = 1, ψ(0) = φ(0) = 0:
      J(ψ, φ) = ψ(−1) · J(ψ, μ),   μ(x) = ψ(x⁻¹) φ(x⁻¹)   (μ = conj(ψφ)),
  by the involution t ↦ t/(t − 1) of 𝔽_p ∖ {1} (fl, fixing 1):  fl_fl, fl_sub (fl(s) − 1 = (s − 1)⁻¹), iv_neg1 ((−1)⁻¹ = −1).
  Used for the quintic character: J(χ, χ³) = J(χ, χ) and J(χ², χ) = J(χ², χ²), so A = J(χ,χ)J(χ²,χ)J(χ³,χ) = J(χ,χ)² σ₂(J(χ,χ)).
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.JacobiGauss

namespace JacRefl

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius CharSumGen

variable {S : Type} (E : CRing S) (j : Nat)

theorem neg1_ne : ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one) ≠ (ring (j + 1 + 1)).zero := fun e => PowerSum.one_ne_zero' (j + 1) (by
  calc (ring (j + 1 + 1)).one = (ring (j + 1 + 1)).neg ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one) := (neg_neg' (ring (j + 1 + 1)) _).symm
    _ = (ring (j + 1 + 1)).neg (ring (j + 1 + 1)).zero := by rw [e]
    _ = (ring (j + 1 + 1)).zero := by lib_ring)

theorem iv_neg1 (hpr : ∀ d, Dv d (j + 1 + 1 + 1) → d = 1 ∨ d = j + 1 + 1 + 1) : iv j ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one) = ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one) := by
  have h := iv_mul j hpr ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one) (neg1_ne j)
  calc iv j ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one) = (ring (j + 1 + 1)).mul ((ring (j + 1 + 1)).mul (iv j ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one)) ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one)) ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one) := by lib_ring
    _ = ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one) := by rw [h]; lib_ring

def fl (s : Zp (j + 1 + 1)) : Zp (j + 1 + 1) := if s = (ring (j + 1 + 1)).one then (ring (j + 1 + 1)).one else (ring (j + 1 + 1)).mul s (iv j ((ring (j + 1 + 1)).add s ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one)))

theorem sub_ne (s : Zp (j + 1 + 1)) (hs : s ≠ (ring (j + 1 + 1)).one) : (ring (j + 1 + 1)).add s ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one) ≠ (ring (j + 1 + 1)).zero := fun e => hs (by
  calc s = (ring (j + 1 + 1)).add ((ring (j + 1 + 1)).add s ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one)) (ring (j + 1 + 1)).one := by lib_ring
    _ = (ring (j + 1 + 1)).one := by rw [e]; lib_ring)

theorem fl_ne (s : Zp (j + 1 + 1)) (hs : s ≠ (ring (j + 1 + 1)).one) : fl j s = (ring (j + 1 + 1)).mul s (iv j ((ring (j + 1 + 1)).add s ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one))) := by
  unfold fl; rw [ite_neg' _ _ hs]

theorem fl_sub (hpr : ∀ d, Dv d (j + 1 + 1 + 1) → d = 1 ∨ d = j + 1 + 1 + 1) (s : Zp (j + 1 + 1)) (hs : s ≠ (ring (j + 1 + 1)).one) : (ring (j + 1 + 1)).add (fl j s) ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one) = iv j ((ring (j + 1 + 1)).add s ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one)) := by
  have hu := iv_mul j hpr _ (sub_ne j s hs)
  rw [fl_ne j s hs]
  calc (ring (j + 1 + 1)).add ((ring (j + 1 + 1)).mul s (iv j ((ring (j + 1 + 1)).add s ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one)))) ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one)
      = (ring (j + 1 + 1)).add ((ring (j + 1 + 1)).add ((ring (j + 1 + 1)).mul (iv j ((ring (j + 1 + 1)).add s ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one))) ((ring (j + 1 + 1)).add s ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one))) (iv j ((ring (j + 1 + 1)).add s ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one)))) ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one) := by lib_ring
    _ = iv j ((ring (j + 1 + 1)).add s ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one)) := by rw [hu]; lib_ring

theorem fl_ne1 (hpr : ∀ d, Dv d (j + 1 + 1 + 1) → d = 1 ∨ d = j + 1 + 1 + 1) (s : Zp (j + 1 + 1)) (hs : s ≠ (ring (j + 1 + 1)).one) : fl j s ≠ (ring (j + 1 + 1)).one := fun e => by
  have h1 := fl_sub j hpr s hs
  rw [e, show (ring (j + 1 + 1)).add (ring (j + 1 + 1)).one ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one) = (ring (j + 1 + 1)).zero by lib_ring] at h1
  have hu := iv_mul j hpr _ (sub_ne j s hs)
  rw [← h1, zero_mul'] at hu
  exact PowerSum.one_ne_zero' (j + 1) hu.symm

theorem fl_fl (hpr : ∀ d, Dv d (j + 1 + 1 + 1) → d = 1 ∨ d = j + 1 + 1 + 1) (s : Zp (j + 1 + 1)) : fl j (fl j s) = s := by
  by_cases hs : s = (ring (j + 1 + 1)).one
  · rw [hs]; unfold fl; rw [ite_pos' _ _ rfl, ite_pos' _ _ rfl]
  · have hu := iv_mul j hpr _ (sub_ne j s hs)
    rw [fl_ne j _ (fl_ne1 j hpr s hs), fl_sub j hpr s hs, iv_iv j hpr, fl_ne j s hs]
    calc (ring (j + 1 + 1)).mul ((ring (j + 1 + 1)).mul s (iv j ((ring (j + 1 + 1)).add s ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one)))) ((ring (j + 1 + 1)).add s ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one))
        = (ring (j + 1 + 1)).mul s ((ring (j + 1 + 1)).mul (iv j ((ring (j + 1 + 1)).add s ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one))) ((ring (j + 1 + 1)).add s ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one))) := by lib_ring
      _ = s := by rw [hu]; lib_ring

/-- **J(ψ, φ) = ψ(−1) J(ψ, μ)**, μ(x) = ψ(x⁻¹)φ(x⁻¹). -/
theorem jac_refl (hpr : ∀ d, Dv d (j + 1 + 1 + 1) → d = 1 ∨ d = j + 1 + 1 + 1) (ψ φ : Zp (j + 1 + 1) → S) (hψm : ∀ x y, ψ ((ring (j + 1 + 1)).mul x y) = E.mul (ψ x) (ψ y)) (hφm : ∀ x y, φ ((ring (j + 1 + 1)).mul x y) = E.mul (φ x) (φ y)) (hψ1 : ψ (ring (j + 1 + 1)).one = E.one) (hφ0 : φ (ring (j + 1 + 1)).zero = E.zero) (hψ0 : ψ (ring (j + 1 + 1)).zero = E.zero) :
    J2 E j ψ φ = E.mul (ψ ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one)) (J2 E j ψ (fun x => E.mul (ψ (iv j x)) (φ (iv j x)))) := by
  have hpm : E.mul (ψ ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one)) (ψ ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one)) = E.one := by
    rw [← hψm, show (ring (j + 1 + 1)).mul ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one) ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one) = (ring (j + 1 + 1)).one by lib_ring, hψ1]
  have hre : sumK E (fun s => E.mul (ψ (fl j s)) (φ ((ring (j + 1 + 1)).add (ring (j + 1 + 1)).one ((ring (j + 1 + 1)).neg (fl j s))))) (LL j)
      = sumK E (fun t => E.mul (ψ t) (φ ((ring (j + 1 + 1)).add (ring (j + 1 + 1)).one ((ring (j + 1 + 1)).neg t)))) (LL j) :=
    reindex E _ (CMInert.complete_allZ (j + 1 + 1) E) (fl j) (fl j) (fl_fl j hpr) (fl_fl j hpr)
      (fun t => E.mul (ψ t) (φ ((ring (j + 1 + 1)).add (ring (j + 1 + 1)).one ((ring (j + 1 + 1)).neg t))))
  have pt : ∀ s, E.mul (ψ (fl j s)) (φ ((ring (j + 1 + 1)).add (ring (j + 1 + 1)).one ((ring (j + 1 + 1)).neg (fl j s))))
      = E.mul (ψ ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one)) (E.mul (ψ s) (E.mul (ψ (iv j ((ring (j + 1 + 1)).add (ring (j + 1 + 1)).one ((ring (j + 1 + 1)).neg s)))) (φ (iv j ((ring (j + 1 + 1)).add (ring (j + 1 + 1)).one ((ring (j + 1 + 1)).neg s)))))) := fun s => by
    by_cases hs : s = (ring (j + 1 + 1)).one
    · rw [hs]; unfold fl; rw [ite_pos' _ _ rfl, show (ring (j + 1 + 1)).add (ring (j + 1 + 1)).one ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one) = (ring (j + 1 + 1)).zero by lib_ring, iv_zero, hφ0, hψ0]; lib_ring
    · have e1 : (ring (j + 1 + 1)).add (ring (j + 1 + 1)).one ((ring (j + 1 + 1)).neg (fl j s)) = (ring (j + 1 + 1)).mul ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one) (iv j ((ring (j + 1 + 1)).add s ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one))) := by
        rw [← fl_sub j hpr s hs]; lib_ring
      have e2 : (ring (j + 1 + 1)).add (ring (j + 1 + 1)).one ((ring (j + 1 + 1)).neg s) = (ring (j + 1 + 1)).mul ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one) ((ring (j + 1 + 1)).add s ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one)) := by lib_ring
      rw [e1, e2, iv_mulmul, iv_neg1 j hpr, fl_ne j s hs, hψm, hψm, hφm]
      calc E.mul (E.mul (ψ s) (ψ (iv j ((ring (j + 1 + 1)).add s ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one))))) (E.mul (φ ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one)) (φ (iv j ((ring (j + 1 + 1)).add s ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one)))))
          = E.mul (E.mul (ψ ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one)) (ψ ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one))) (E.mul (E.mul (ψ s) (ψ (iv j ((ring (j + 1 + 1)).add s ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one))))) (E.mul (φ ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one)) (φ (iv j ((ring (j + 1 + 1)).add s ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one)))))) := by rw [hpm]; lib_ring
        _ = _ := by lib_ring
  unfold J2
  rw [← hre, sumK_ext E _ _ pt]
  exact (mul_sumK E _ _ _).symm

end JacRefl

#print axioms JacRefl.neg1_ne
#print axioms JacRefl.iv_neg1
#print axioms JacRefl.sub_ne
#print axioms JacRefl.fl_ne
#print axioms JacRefl.fl_sub
#print axioms JacRefl.fl_ne1
#print axioms JacRefl.fl_fl
#print axioms JacRefl.jac_refl
