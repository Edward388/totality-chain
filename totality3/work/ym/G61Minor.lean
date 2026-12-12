/-
  ym/G61Minor — T45, G61a hypotheses: a nonnegative sequence that is adjacent-log-concave
  (A_k A_{k+2} ≤ A_{k+1}²) and nonzero on 0..N has all gapped 2×2 minors nonnegative:
    A_j A_{j+d+2} ≤ A_{j+1} A_{j+d+1}   whenever j + d + 1 ≤ N.
  Induction on the gap d, cancelling A_{j+d+1} ≠ 0. Lean 4 core only, no axioms.
-/
import ym.TripleE

namespace G61Minor

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem minor (A : Nat → R) (N : Nat) (hnn : ∀ i, O.le K.zero (A i)) (hne : ∀ i, i ≤ N → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1)))) :
    ∀ d j, j + d + 1 ≤ N → O.le (K.mul (A j) (A (j + d + 2))) (K.mul (A (j + 1)) (A (j + d + 1)))
  | 0, j, _ => by
    have := hlc j
    rw [show j + 0 + 2 = j + 2 from rfl, show j + 0 + 1 = j + 1 from rfl]; exact this
  | d + 1, j, h => by
    have ih := minor A N hnn hne hlc d j (Nat.le_of_succ_le (show j + d + 1 + 1 ≤ N by rw [show j + d + 1 + 1 = j + (d + 1) + 1 by lib_nat]; exact h))
    -- c = A_{j+d+2} ≠ 0
    have hc := hne (j + d + 2) (by rw [show j + d + 2 = j + (d + 1) + 1 by lib_nat]; exact h)
    have l := hlc (j + d + 1)
    rw [show j + d + 1 + 2 = j + (d + 1) + 2 by lib_nat, show j + d + 1 + 1 = j + d + 2 by lib_nat] at l
    -- A_j A_{j+d+3} A_{j+d+1} ≤ A_j A_{j+d+2}² ≤ A_{j+1} A_{j+d+1} A_{j+d+2}
    have s1 := O.mul_le_mul_right _ _ (A j) l (hnn j)
    have s2 := O.mul_le_mul_right _ _ (A (j + d + 2)) ih (hnn _)
    show O.le (K.mul (A j) (A (j + (d + 1) + 2))) (K.mul (A (j + 1)) (A (j + (d + 1) + 1)))
    rw [show j + (d + 1) + 1 = j + d + 2 by lib_nat]
    -- cancel A_{j+d+1}? use c = A_{j+d+1} if nonzero, else handle: here cancel A_{j+d+1}
    have hc1 := hne (j + d + 1) (Nat.le_of_succ_le (show j + d + 1 + 1 ≤ N by rw [show j + d + 1 + 1 = j + (d + 1) + 1 by lib_nat]; exact h))
    apply O.pos_cancel _ _ (A (j + d + 1)) (hnn _) hc1
    refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ s1 (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_)
      (O.le_trans _ _ _ s2 (TripleE.le_of_eq' K O _ _ ?_))))
    · lib_ring
    · lib_ring
    · lib_ring

end G61Minor

#print axioms G61Minor.minor
