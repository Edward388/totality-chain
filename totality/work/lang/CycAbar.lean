/-
  lang/CycAbar — T49/T54 (every prime ℓ = k + 2 ≥ 3): **A·Ā = p^(ℓ−2) in ℤ[ζ_ℓ] = ℤ[C_ℓ]/(N)**, so the primary element A
  has no prime factors outside p; with the valuations v_(P_c)(A) = ℓ − 1 − c (ValC5) this is its full factorisation.
  ψ = u^dlog (CycChar.psi, u = [σ]), ψ̄ = ψ∘ι:
    pair_norm    J(ψ^(a+1), ψ)·J(ψ̄^(a+1), ψ̄) = p               (a + 2 < ℓ; JacNormPair.jac_norm2 in the quotient)
    jpr_norm     ∏_(i ≤ m) J(ψ^i, ψ) · ∏_(i ≤ m) J(ψ̄^i, ψ̄) = p^m
    A_norm       A(ψ)·A(ψ̄) = p^(ℓ−2)
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.CycNorm
import lang.JacNormPair
import lang.EisBridge
import lang.PrimA

namespace CycAbar

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob CharSumGen

variable (j : Nat) (g : Zp (j + 1 + 1)) (hpr : ∀ d, Dv d (j + 1 + 1 + 1) → d = 1 ∨ d = j + 1 + 1 + 1)
  (hg : OrdMul.Ord (ring (j + 1 + 1)) g (j + 1 + 1))
  (k t : Nat) (hℓ : ∀ d, Dv d (k + 1 + 1) → d = 1 ∨ d = k + 1 + 1) (hN : j + 1 + 1 = (k + 1 + 1) * (t + 1))

theorem rearr {R : Type} (T : CRing R) (X a Y b : R) : T.mul (T.mul X a) (T.mul Y b) = T.mul (T.mul X Y) (T.mul a b) := by
  lib_ring

include hN in
theorem hu_ell : pw (CycRing.cyc LibInt.intR (k + 1)) (CycUnit.u LibInt.intR (k + 1)) (j + 1 + 1) = (CycRing.cyc LibInt.intR (k + 1)).one := by
  rw [hN, ← TwoPower.pwpow, CycUnit.u_ell]
  exact NthEis.pw_one _ _

include hN in
theorem hw_u (c : Nat) : pw (CycRing.cyc LibInt.intR (k + 1)) (pw (CycRing.cyc LibInt.intR (k + 1)) (CycUnit.u LibInt.intR (k + 1)) c) (j + 1 + 1) =
    (CycRing.cyc LibInt.intR (k + 1)).one := by
  rw [TwoPower.pwpow, show c * (j + 1 + 1) = (k + 1 + 1) * ((t + 1) * c) by rw [hN]; lib_nat, ← TwoPower.pwpow, CycUnit.u_ell]
  exact NthEis.pw_one _ _

include hpr hg hℓ hN in
/-- **J(ψ^(a+1), ψ)·J(ψ̄^(a+1), ψ̄) = p**. -/
theorem pair_norm (a : Nat) (ha : a + 1 + 1 < k + 1 + 1) :
    (CycRing.cyc LibInt.intR (k + 1)).mul
        (J2 (CycRing.cyc LibInt.intR (k + 1)) j
          (psp (CycRing.cyc LibInt.intR (k + 1)) j (CycChar.psi (j + 1) g (CycRing.cyc LibInt.intR (k + 1)) (CycUnit.u LibInt.intR (k + 1))) (a + 1))
          (CycChar.psi (j + 1) g (CycRing.cyc LibInt.intR (k + 1)) (CycUnit.u LibInt.intR (k + 1))))
        (J2 (CycRing.cyc LibInt.intR (k + 1)) j
          (fun x => psp (CycRing.cyc LibInt.intR (k + 1)) j (CycChar.psi (j + 1) g (CycRing.cyc LibInt.intR (k + 1)) (CycUnit.u LibInt.intR (k + 1))) (a + 1) (iv j x))
          (fun x => CycChar.psi (j + 1) g (CycRing.cyc LibInt.intR (k + 1)) (CycUnit.u LibInt.intR (k + 1)) (iv j x))) =
      Pp (CycRing.cyc LibInt.intR (k + 1)) j := by
  have hχ : ∀ x, psp (CycRing.cyc LibInt.intR (k + 1)) j (CycChar.psi (j + 1) g (CycRing.cyc LibInt.intR (k + 1)) (CycUnit.u LibInt.intR (k + 1))) (a + 1) x =
      CycChar.psi (j + 1) g (CycRing.cyc LibInt.intR (k + 1)) (pw (CycRing.cyc LibInt.intR (k + 1)) (CycUnit.u LibInt.intR (k + 1)) (a + 1)) x :=
    fun x => CycChar.psi_pow (j + 1) g _ _ x a
  have hν : ∀ x, (CycRing.cyc LibInt.intR (k + 1)).mul
      (psp (CycRing.cyc LibInt.intR (k + 1)) j (CycChar.psi (j + 1) g (CycRing.cyc LibInt.intR (k + 1)) (CycUnit.u LibInt.intR (k + 1))) (a + 1) x)
      (CycChar.psi (j + 1) g (CycRing.cyc LibInt.intR (k + 1)) (CycUnit.u LibInt.intR (k + 1)) x) =
      CycChar.psi (j + 1) g (CycRing.cyc LibInt.intR (k + 1)) (pw (CycRing.cyc LibInt.intR (k + 1)) (CycUnit.u LibInt.intR (k + 1)) (a + 1 + 1)) x :=
    fun x => CycChar.psi_pow (j + 1) g _ _ x (a + 1)
  have hu1 : CycChar.psi (j + 1) g (CycRing.cyc LibInt.intR (k + 1)) (CycUnit.u LibInt.intR (k + 1)) =
      CycChar.psi (j + 1) g (CycRing.cyc LibInt.intR (k + 1)) (pw (CycRing.cyc LibInt.intR (k + 1)) (CycUnit.u LibInt.intR (k + 1)) (0 + 1)) := by
    rw [show pw (CycRing.cyc LibInt.intR (k + 1)) (CycUnit.u LibInt.intR (k + 1)) (0 + 1) = CycUnit.u LibInt.intR (k + 1) by
      show (CycRing.cyc LibInt.intR (k + 1)).mul (CycRing.cyc LibInt.intR (k + 1)).one (CycUnit.u LibInt.intR (k + 1)) = _; lib_ring]
  have hs : ∀ c, c + 1 < k + 1 + 1 → sumK (CycRing.cyc LibInt.intR (k + 1))
      (CycChar.psi (j + 1) g (CycRing.cyc LibInt.intR (k + 1)) (pw (CycRing.cyc LibInt.intR (k + 1)) (CycUnit.u LibInt.intR (k + 1)) (c + 1))) (LL j) =
      (CycRing.cyc LibInt.intR (k + 1)).zero := fun c hc =>
    CycChar.sum_psi (j + 1) g _ hpr hg _ (k + 1 + 1) (t + 1) hN (CycUnit.gs_u LibInt.intR k hℓ (c + 1) (CycFq.small_ne k c hc))
  have ha1 : a + 1 < k + 1 + 1 := Nat.lt_trans (Nat.lt_succ_self _) ha
  have hsν : sumK (CycRing.cyc LibInt.intR (k + 1)) (fun x => (CycRing.cyc LibInt.intR (k + 1)).mul
      (psp (CycRing.cyc LibInt.intR (k + 1)) j (CycChar.psi (j + 1) g (CycRing.cyc LibInt.intR (k + 1)) (CycUnit.u LibInt.intR (k + 1))) (a + 1) x)
      (CycChar.psi (j + 1) g (CycRing.cyc LibInt.intR (k + 1)) (CycUnit.u LibInt.intR (k + 1)) x)) (LL j) =
      (CycRing.cyc LibInt.intR (k + 1)).zero :=
    (sumK_ext _ _ _ hν (LL j)).trans (hs (a + 1) ha)
  refine CharSumGen.jac_norm2 (CycRing.cyc LibInt.intR (k + 1)) j hpr _ _
    (fun x y => by rw [hχ, hχ, hχ]; exact CycChar.psi_mul (j + 1) g _ hpr hg _ (hw_u j k t hN (a + 1)) x y)
    (by rw [hχ]; exact CycChar.psi_one (j + 1) g _ hpr hg _)
    (by rw [hχ]; exact CycChar.psi_zero (j + 1) g _ _)
    ((sumK_ext _ _ _ hχ (LL j)).trans (hs a ha1))
    (CycChar.psi_mul (j + 1) g _ hpr hg _ (hu_ell j k t hN))
    (CycChar.psi_one (j + 1) g _ hpr hg _) (CycChar.psi_zero (j + 1) g _ _)
    (by rw [hu1]; exact hs 0 (Nat.succ_lt_succ (Nat.zero_lt_succ k)))
    hsν
    ((reindex (CycRing.cyc LibInt.intR (k + 1)) (LL j) (CMInert.complete_allZ (j + 1 + 1) _) (iv j) (iv j)
      (CharSumGen.iv_iv j hpr) (CharSumGen.iv_iv j hpr) (fun x => (CycRing.cyc LibInt.intR (k + 1)).mul
        (psp (CycRing.cyc LibInt.intR (k + 1)) j (CycChar.psi (j + 1) g (CycRing.cyc LibInt.intR (k + 1)) (CycUnit.u LibInt.intR (k + 1))) (a + 1) x)
        (CycChar.psi (j + 1) g (CycRing.cyc LibInt.intR (k + 1)) (CycUnit.u LibInt.intR (k + 1)) x))).trans hsν) ?_
  intro x y hxy
  apply CycNorm.cancel (k + 1) (j + 1) x y
  have e : ∀ z, (CycRing.cyc LibInt.intR (k + 1)).mul z
      ((CycRing.cyc LibInt.intR (k + 1)).add (Pp (CycRing.cyc LibInt.intR (k + 1)) j) ((CycRing.cyc LibInt.intR (k + 1)).neg (CycRing.cyc LibInt.intR (k + 1)).one)) =
      nsm (CycRing.cyc LibInt.intR (k + 1)) (j + 1 + 1) z := fun z => by
    rw [NthEis.pp_nsm, Teich.nsm_one_mul (CycRing.cyc LibInt.intR (k + 1)) (j + 1 + 1) z]
    show (CycRing.cyc LibInt.intR (k + 1)).mul z ((CycRing.cyc LibInt.intR (k + 1)).add
      ((CycRing.cyc LibInt.intR (k + 1)).add (nsm (CycRing.cyc LibInt.intR (k + 1)) (j + 1 + 1) (CycRing.cyc LibInt.intR (k + 1)).one)
        (CycRing.cyc LibInt.intR (k + 1)).one) ((CycRing.cyc LibInt.intR (k + 1)).neg (CycRing.cyc LibInt.intR (k + 1)).one)) = _
    lib_ring
  rw [← e x, ← e y]
  exact hxy

include hpr hg hℓ hN in
/-- **∏_(i ≤ m) J(ψ^i, ψ) · ∏_(i ≤ m) J(ψ̄^i, ψ̄) = p^m** (m ≤ ℓ − 2). -/
theorem jpr_norm : ∀ m, m ≤ k →
    (CycRing.cyc LibInt.intR (k + 1)).mul
        (jpr (CycRing.cyc LibInt.intR (k + 1)) j (CycChar.psi (j + 1) g (CycRing.cyc LibInt.intR (k + 1)) (CycUnit.u LibInt.intR (k + 1))) m)
        (jpr (CycRing.cyc LibInt.intR (k + 1)) j
          (fun x => CycChar.psi (j + 1) g (CycRing.cyc LibInt.intR (k + 1)) (CycUnit.u LibInt.intR (k + 1)) (iv j x)) m) =
      pw (CycRing.cyc LibInt.intR (k + 1)) (Pp (CycRing.cyc LibInt.intR (k + 1)) j) m
  | 0, _ => by
    show (CycRing.cyc LibInt.intR (k + 1)).mul (CycRing.cyc LibInt.intR (k + 1)).one (CycRing.cyc LibInt.intR (k + 1)).one =
      (CycRing.cyc LibInt.intR (k + 1)).one
    lib_ring
  | m + 1, h => by
    have ih := jpr_norm m (Nat.le_trans (Nat.le_succ m) h)
    have hp := pair_norm j g hpr hg k t hℓ hN m (Nat.lt_succ_of_le (Nat.succ_le_succ h))
    show (CycRing.cyc LibInt.intR (k + 1)).mul
        ((CycRing.cyc LibInt.intR (k + 1)).mul
          (jpr (CycRing.cyc LibInt.intR (k + 1)) j (CycChar.psi (j + 1) g (CycRing.cyc LibInt.intR (k + 1)) (CycUnit.u LibInt.intR (k + 1))) m)
          (J2 (CycRing.cyc LibInt.intR (k + 1)) j
            (psp (CycRing.cyc LibInt.intR (k + 1)) j (CycChar.psi (j + 1) g (CycRing.cyc LibInt.intR (k + 1)) (CycUnit.u LibInt.intR (k + 1))) (m + 1))
            (CycChar.psi (j + 1) g (CycRing.cyc LibInt.intR (k + 1)) (CycUnit.u LibInt.intR (k + 1)))))
        ((CycRing.cyc LibInt.intR (k + 1)).mul
          (jpr (CycRing.cyc LibInt.intR (k + 1)) j
            (fun x => CycChar.psi (j + 1) g (CycRing.cyc LibInt.intR (k + 1)) (CycUnit.u LibInt.intR (k + 1)) (iv j x)) m)
          (J2 (CycRing.cyc LibInt.intR (k + 1)) j
            (fun x => psp (CycRing.cyc LibInt.intR (k + 1)) j (CycChar.psi (j + 1) g (CycRing.cyc LibInt.intR (k + 1)) (CycUnit.u LibInt.intR (k + 1))) (m + 1) (iv j x))
            (fun x => CycChar.psi (j + 1) g (CycRing.cyc LibInt.intR (k + 1)) (CycUnit.u LibInt.intR (k + 1)) (iv j x)))) =
      (CycRing.cyc LibInt.intR (k + 1)).mul (pw (CycRing.cyc LibInt.intR (k + 1)) (Pp (CycRing.cyc LibInt.intR (k + 1)) j) m)
        (Pp (CycRing.cyc LibInt.intR (k + 1)) j)
    rw [← ih, ← hp]
    lib_ring

include hpr hg hℓ hN in
/-- **A(ψ)·A(ψ̄) = p^(ℓ−2) in ℤ[ζ_ℓ]**. -/
theorem A_norm :
    (CycRing.cyc LibInt.intR (k + 1)).mul
        (EisBridge.AA (CycRing.cyc LibInt.intR (k + 1)) j (CycChar.psi (j + 1) g (CycRing.cyc LibInt.intR (k + 1)) (CycUnit.u LibInt.intR (k + 1))) k)
        (EisBridge.AA (CycRing.cyc LibInt.intR (k + 1)) j
          (fun x => CycChar.psi (j + 1) g (CycRing.cyc LibInt.intR (k + 1)) (CycUnit.u LibInt.intR (k + 1)) (iv j x)) k) =
      pw (CycRing.cyc LibInt.intR (k + 1)) (Pp (CycRing.cyc LibInt.intR (k + 1)) j) k := by
  have hy : iv j ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one) ≠ (ring (j + 1 + 1)).zero := fun h => by
    have := CharSumGen.iv_mul j hpr _ (PrimA.neg_one_ne j)
    rw [h] at this
    exact PowerSum.one_ne_zero' (j + 1) (this.symm.trans (by lib_ring))
  have h1 : (ring (j + 1 + 1)).mul (iv j ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one))
      (iv j (iv j ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one))) = (ring (j + 1 + 1)).one := by
    rw [(ring (j + 1 + 1)).mul_comm]
    exact CharSumGen.iv_mul j hpr _ hy
  have hc : (CycRing.cyc LibInt.intR (k + 1)).mul
      (CycChar.psi (j + 1) g (CycRing.cyc LibInt.intR (k + 1)) (CycUnit.u LibInt.intR (k + 1)) (iv j ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one)))
      (CycChar.psi (j + 1) g (CycRing.cyc LibInt.intR (k + 1)) (CycUnit.u LibInt.intR (k + 1)) (iv j (iv j ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one)))) =
      (CycRing.cyc LibInt.intR (k + 1)).one := by
    rw [← CycChar.psi_mul (j + 1) g _ hpr hg _ (hu_ell j k t hN), h1]
    exact CycChar.psi_one (j + 1) g _ hpr hg _
  have hj := jpr_norm j g hpr hg k t hℓ hN k (Nat.le_refl k)
  show (CycRing.cyc LibInt.intR (k + 1)).mul
      ((CycRing.cyc LibInt.intR (k + 1)).mul
        (jpr (CycRing.cyc LibInt.intR (k + 1)) j (CycChar.psi (j + 1) g (CycRing.cyc LibInt.intR (k + 1)) (CycUnit.u LibInt.intR (k + 1))) k)
        (CycChar.psi (j + 1) g (CycRing.cyc LibInt.intR (k + 1)) (CycUnit.u LibInt.intR (k + 1)) (iv j ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one))))
      ((CycRing.cyc LibInt.intR (k + 1)).mul
        (jpr (CycRing.cyc LibInt.intR (k + 1)) j
          (fun x => CycChar.psi (j + 1) g (CycRing.cyc LibInt.intR (k + 1)) (CycUnit.u LibInt.intR (k + 1)) (iv j x)) k)
        (CycChar.psi (j + 1) g (CycRing.cyc LibInt.intR (k + 1)) (CycUnit.u LibInt.intR (k + 1))
          (iv j (iv j ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one))))) = _
  rw [rearr, hc, ← hj]
  lib_ring

end CycAbar

#print axioms CycAbar.rearr
#print axioms CycAbar.hu_ell
#print axioms CycAbar.hw_u
#print axioms CycAbar.pair_norm
#print axioms CycAbar.jpr_norm
#print axioms CycAbar.A_norm
