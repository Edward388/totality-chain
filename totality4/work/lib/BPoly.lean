/-
  lib/BPoly.lean — T46 shared library: the Hilbert 90 polynomial B_z(x) = Σ_(j<e) N_j(z) x^(p^j) in R[x]:
    BP, evP_BP     B_z(θ) = b_θ = Σ_(j<e) N_j(z) θ^(p^j)       (lib/H90Witness.bW)
    low_BP         coefficients of B_z (e) at index ≥ p^e are 0 (k ≥ 1)
    top_BP         the coefficient of x^(p^e) in B_z (e+1) is N_e(z)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AddH90Full

namespace LibBPoly
open DetChain LibRing LibPolyCRing LibPolyEv LibNormFp LibH90Witness

variable {R : Type} [DecidableEq R] (K : CRing R) (k : Nat)

/-- Σ_(j<e) N_j(z) x^(p^j). -/
def BP (z : R) : Nat → Pt K
  | 0 => (polyR K).zero
  | e + 1 => (polyR K).add (BP z e) ((polyR K).mul (Cp K (nrmF K k z e)) (pw (polyR K) (Xp K) ((k + 1) ^ e)))

theorem evP_BP (z θ : R) : ∀ e, evP K θ (BP K k z e) = bW K k z θ e
  | 0 => rfl
  | e + 1 => by
    show evP K θ ((polyR K).add (BP K k z e) ((polyR K).mul (Cp K (nrmF K k z e)) (pw (polyR K) (Xp K) ((k + 1) ^ e)))) =
      K.add (bW K k z θ e) (K.mul (nrmF K k z e) (pw K θ ((k + 1) ^ e)))
    rw [evP_add, evP_mul, evP_C, LibPtFrobRoot.evP_pwX, evP_BP z θ e]

theorem low_BP (h10 : K.one ≠ K.zero) (k' : Nat) (hk : k = k' + 1) (z : R) :
    ∀ e j, (k + 1) ^ e ≤ j → LibSylvRes.cf K (BP K k z e).1 j = K.zero
  | 0, _, _ => rfl
  | e + 1, j, hj => by
    have hlt : (k + 1) ^ e < (k + 1) ^ (e + 1) := by rw [hk]; exact LibTrP.pow_lt_succ k' e
    show LibSylvRes.cf K ((polyR K).add (BP K k z e) ((polyR K).mul (Cp K (nrmF K k z e)) (pw (polyR K) (Xp K) ((k + 1) ^ e)))).1 j = K.zero
    rw [LibPtDivMonic.cf_addT, LibPtDivMonic.cf_CmulT, low_BP h10 k' hk z e j (Nat.le_trans (Nat.le_of_lt hlt) hj),
      (LibPtXpX.monic_pwX K h10 _).2 j (Nat.lt_of_lt_of_le hlt hj)]
    lib_ring

theorem top_BP (h10 : K.one ≠ K.zero) (k' : Nat) (hk : k = k' + 1) (z : R) (e : Nat) :
    LibSylvRes.cf K (BP K k z (e + 1)).1 ((k + 1) ^ e) = nrmF K k z e ∧
    ∀ j, (k + 1) ^ e < j → LibSylvRes.cf K (BP K k z (e + 1)).1 j = K.zero := by
  have hm := LibPtXpX.monic_pwX K h10 ((k + 1) ^ e)
  refine ⟨?_, fun j hj => ?_⟩
  · show LibSylvRes.cf K ((polyR K).add (BP K k z e) ((polyR K).mul (Cp K (nrmF K k z e)) (pw (polyR K) (Xp K) ((k + 1) ^ e)))).1 ((k + 1) ^ e) = _
    rw [LibPtDivMonic.cf_addT, LibPtDivMonic.cf_CmulT, low_BP K k h10 k' hk z e _ (Nat.le_refl _), hm.1]
    generalize nrmF K k z e = u; lib_ring
  · show LibSylvRes.cf K ((polyR K).add (BP K k z e) ((polyR K).mul (Cp K (nrmF K k z e)) (pw (polyR K) (Xp K) ((k + 1) ^ e)))).1 j = K.zero
    rw [LibPtDivMonic.cf_addT, LibPtDivMonic.cf_CmulT, low_BP K k h10 k' hk z e _ (Nat.le_of_lt hj), hm.2 j hj]
    generalize nrmF K k z e = u; lib_ring

end LibBPoly

#print axioms LibBPoly.evP_BP
#print axioms LibBPoly.low_BP
#print axioms LibBPoly.top_BP
