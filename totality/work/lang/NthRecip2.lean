/-
  lang/NthRecip2 — T49, cycle 610: **non-vacuity check of NthRecip: the case n = 2**. With ψ = the Legendre symbol χ_p cast into 𝔽_q
  (q = 2r + 3), every hypothesis of CharSumGen.nth_recip is met (ψ² nontriviality is vacuous for n = 2, ψ = ψ∘ι, Fermat in 𝔽_q), and it gives
    χ_p(q^(−1)) = (χ_p(−1)·p)^((q−1)/2)   in 𝔽_q,
  i.e. Euler's criterion for p* = χ_p(−1)p modulo q: quadratic reciprocity (compare GaussQR.qr_gauss).
  Lean 4 core only, proofs by hand (lib_int, lib_ring), no axioms.
-/
import lang.NthRecip
import lang.GaussQR
import lang.IntCast

namespace CharSumGen

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius QChar ConicSum
open LibRing (castZ castN)

variable (m r : Nat)

theorem castZ_sum {A : Type} (f : A → Int) : ∀ l : List A,
    castZ (ring (2 * r + 1 + 1)) (sumK LibInt.intR f l) = sumK (ring (2 * r + 1 + 1)) (fun a => castZ (ring (2 * r + 1 + 1)) (f a)) l
  | [] => rfl
  | a :: l => by
    show castZ (ring (2 * r + 1 + 1)) (f a + sumK LibInt.intR f l) = _
    rw [IntCast.castZ_add, castZ_sum f l]; rfl

/-- **n = 2**: χ_p(q⁻¹) = (χ_p(−1)·p)^(r+1) in 𝔽_q, from the general criterion. -/
theorem nth_recip_two (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1)
    (hq : ∀ d, Dv d (2 * r + 1 + 1 + 1) → d = 1 ∨ d = 2 * r + 1 + 1 + 1)
    (hQ : nsm (ring (2 * m + 1 + 1)) (2 * r + 1 + 1 + 1) (ring (2 * m + 1 + 1)).one ≠ (ring (2 * m + 1 + 1)).zero) :
    castZ (ring (2 * r + 1 + 1)) (chi m (pw (ring (2 * m + 1 + 1)) (nsm (ring (2 * m + 1 + 1)) (2 * r + 1 + 1 + 1) (ring (2 * m + 1 + 1)).one) (2 * m + 1))) =
      pw (ring (2 * r + 1 + 1)) ((ring (2 * r + 1 + 1)).mul ((ring (2 * r + 1 + 1)).mul (ring (2 * r + 1 + 1)).one
        (castZ (ring (2 * r + 1 + 1)) (chi m (iv (2 * m) ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one))))) (Pp (ring (2 * r + 1 + 1)) (2 * m))) (r + 1) := by
  have h := nth_recip (ring (2 * r + 1 + 1)) (2 * m) hpr (fun a => castZ (ring (2 * r + 1 + 1)) (chi m a))
    (fun x y => by show castZ _ (chi m ((ring (2 * m + 1 + 1)).mul x y)) = _; rw [chi_mul m hpr, HasseDavenport.castZ_mul])
    (by show castZ _ (chi m (ring (2 * m + 1 + 1)).one) = _; rw [chi_one]; exact GaussQR.castZ_one' _)
    (by show castZ _ (chi m (ring (2 * m + 1 + 1)).zero) = _; rw [chi_zero]; rfl)
    (by show sumK _ (fun a => castZ (ring (2 * r + 1 + 1)) (chi m a)) (L m) = _
        rw [← castZ_sum, show sumK LibInt.intR (chi m) (L m) = 0 from chi_sum m hpr]; rfl)
    0 (fun i hi => absurd hi (Nat.not_lt_zero i))
    (fun x => by
      show (ring (2 * r + 1 + 1)).mul (ring (2 * r + 1 + 1)).one (castZ _ (chi m x)) = castZ _ (chi m (pw (ring (2 * m + 1 + 1)) x (2 * m + 1)))
      rw [(ring (2 * r + 1 + 1)).one_mul]
      by_cases hx : x = (ring (2 * m + 1 + 1)).zero
      · rw [hx, show pw (ring (2 * m + 1 + 1)) (ring (2 * m + 1 + 1)).zero (2 * m + 1) = (ring (2 * m + 1 + 1)).zero from ConicSum.iv_zero m]
      · rw [show pw (ring (2 * m + 1 + 1)) x (2 * m + 1) = ConicSum.iv m x from rfl, GaussFrob.chi_inv m hpr x hx])
    (2 * r + 1) hq (char_p (2 * r + 1 + 1)) (fun a => GaussFrob.fermat_q r hq _) hQ (r + 1) (by lib_nat)
  exact h

end CharSumGen

#print axioms CharSumGen.castZ_sum
#print axioms CharSumGen.nth_recip_two
