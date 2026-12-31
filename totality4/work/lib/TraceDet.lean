/-
  lib/TraceDet.lean — T46 shared library, cycle 715 (G596): traces determine the characteristic polynomial coefficients (triangular, any size).

    cv_congr_le   f = f', g = g' for i ≤ k ⇒ cv f g k = cv f' g' k
    c_zero_any    c₀(M) = 1
    trace_det     T (n×n), T' (n'×n') upper triangular, tr T^i = tr T'^i for i = 1…N, 1…N invertible ⇒ c_j(T) = c_j(T') for j ≤ N
  Lean 4 core only, no axioms.
-/
import lib.RSNewton

namespace LibTraceDet
open DetChain LibRing LibNewtonTriAll

variable {R : Type} (K : CRing R)

theorem cv_congr_le : ∀ (k : Nat) (f f' g g' : Nat → R), (∀ i, i ≤ k → f i = f' i) → (∀ i, i ≤ k → g i = g' i) →
    LibNewton.cv K f g k = LibNewton.cv K f' g' k
  | 0, f, f', g, g', hf, hg => by
    show K.mul (f 0) (g 0) = K.mul (f' 0) (g' 0); rw [hf 0 (Nat.le_refl 0), hg 0 (Nat.le_refl 0)]
  | k + 1, f, f', g, g', hf, hg => by
    show K.add (K.mul (f 0) (g (k + 1))) (LibNewton.cv K (fun i => f (i + 1)) g k)
      = K.add (K.mul (f' 0) (g' (k + 1))) (LibNewton.cv K (fun i => f' (i + 1)) g' k)
    rw [hf 0 (Nat.zero_le _), hg (k + 1) (Nat.le_refl _),
      cv_congr_le k _ _ g g' (fun i hi => hf (i + 1) (Nat.succ_le_succ hi)) (fun i hi => hg i (Nat.le_succ_of_le hi))]

theorem c_zero_any (n : Nat) (M : Nat → Nat → R) : LibCharPolyC.c K 0 n M = K.one := by
  rw [LibCoefMinors.c_minors, LibDegSubsets.SG_zero_deg K n _ (fun f g h => by unfold LibPrincMinor.PM; rw [LibPrincMinor.selL_congr n f g (fun i _ => h i)])]
  unfold LibPrincMinor.PM
  rw [LibEsymRec.sel_none]; rfl

/-- **Traces determine the coefficients.** -/
theorem trace_det (n n' N : Nat) (T T' : Nat → Nat → R) (hT : ∀ s t, t < s → T s t = K.zero) (hT' : ∀ s t, t < s → T' s t = K.zero)
    (htr : ∀ i, 1 ≤ i → i ≤ N → LibMat.trace (LibSum.toSemi K) n (LibMat.mpow (LibSum.toSemi K) n T i)
      = LibMat.trace (LibSum.toSemi K) n' (LibMat.mpow (LibSum.toSemi K) n' T' i))
    (hinv : ∀ j, 1 ≤ j → j ≤ N → ∃ u, K.mul (castN K j) u = K.one) :
    ∀ j, j ≤ N → ∀ l, l ≤ j → LibCharPolyC.c K l n T = LibCharPolyC.c K l n' T' := by
  intro j
  induction j with
  | zero => intro _ l hl; rw [Nat.le_antisymm hl (Nat.zero_le _), c_zero_any, c_zero_any]
  | succ j ih =>
    intro hjN l hl
    cases Nat.lt_or_ge l (j + 1) with
    | inl h => exact ih (Nat.le_of_succ_le hjN) l (Nat.le_of_lt_succ h)
    | inr h =>
      have hl' : l = j + 1 := Nat.le_antisymm hl h
      subst hl'
      have e1 := newton_tri K (j + 1) n T hT
      have e2 := newton_tri K (j + 1) n' T' hT'
      have hcv : LibNewton.cv K (qT K n T) (fun l => LibCharPolyC.c K l n T) (j + 1)
          = LibNewton.cv K (qT K n' T') (fun l => LibCharPolyC.c K l n' T') (j + 1) := by
        show K.add (K.mul K.zero _) (LibNewton.cv K (fun i => qT K n T (i + 1)) _ j)
          = K.add (K.mul K.zero _) (LibNewton.cv K (fun i => qT K n' T' (i + 1)) _ j)
        rw [cv_congr_le K j _ (fun i => qT K n' T' (i + 1)) _ (fun l => LibCharPolyC.c K l n' T')
          (fun i hi => by show K.mul _ _ = K.mul _ _; rw [htr (i + 1) (Nat.succ_le_succ (Nat.zero_le i)) (Nat.le_trans (Nat.succ_le_succ hi) hjN)])
          (fun i hi => ih (Nat.le_of_succ_le hjN) i hi)]
        generalize LibCharPolyC.c K (j + 1) n T = a; generalize LibCharPolyC.c K (j + 1) n' T' = b
        generalize LibNewton.cv K (fun i => qT K n' T' (i + 1)) (fun l => LibCharPolyC.c K l n' T') j = x; lib_ring
      obtain ⟨u, hu⟩ := hinv (j + 1) (Nat.succ_le_succ (Nat.zero_le j)) hjN
      have e : K.mul (castN K (j + 1)) (LibCharPolyC.c K (j + 1) n T) = K.mul (castN K (j + 1)) (LibCharPolyC.c K (j + 1) n' T') := by
        rw [← e1, ← e2, hcv]
      calc LibCharPolyC.c K (j + 1) n T = K.mul (K.mul (castN K (j + 1)) u) (LibCharPolyC.c K (j + 1) n T) := by rw [hu]; lib_ring
        _ = K.mul u (K.mul (castN K (j + 1)) (LibCharPolyC.c K (j + 1) n T)) := by lib_ring
        _ = K.mul u (K.mul (castN K (j + 1)) (LibCharPolyC.c K (j + 1) n' T')) := by rw [e]
        _ = K.mul (K.mul (castN K (j + 1)) u) (LibCharPolyC.c K (j + 1) n' T') := by lib_ring
        _ = LibCharPolyC.c K (j + 1) n' T' := by rw [hu]; lib_ring

end LibTraceDet

#print axioms LibTraceDet.cv_congr_le
#print axioms LibTraceDet.trace_det

#print axioms LibTraceDet.c_zero_any
