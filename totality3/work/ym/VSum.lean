/-
  ym/VSum — T45, G56e-4b5f (b): C + E ≥ 0 for the v side of the window ratio (g(k) = 2k·y^{k²}, 0 ≤ y ≤ 1):
      C = Σ_{e<p} [g(j+2e+1)g(j+1) − g(j+2e+2)g(j)],
      E = Σ_{e<p} [g(j+1+2e)g(j+1+2p) − g(j+2+2e)g(j+2p)],
  by pairing the E term e′ with the C term e, e + e′ + 1 = p (VFourG.mirror with t = 2e′+1, d = 2e+1).
  Lean 4 core only, no axioms.
-/
import ym.VFourG
import ym.QBinom

namespace VSum

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem shift (b : Nat → R) : ∀ p, QBinom.sumN K b (p + 1) = K.add (b 0) (QBinom.sumN K (fun e => b (e + 1)) p)
  | 0 => by show K.add K.zero (b 0) = K.add (b 0) K.zero; lib_ring
  | p + 1 => by
    show K.add (QBinom.sumN K b (p + 1)) (b (p + 1)) = K.add (b 0) (K.add (QBinom.sumN K (fun e => b (e + 1)) p) (b (p + 1)))
    rw [shift b p]; lib_ring

theorem neg_sum (h : Nat → R) : ∀ n, QBinom.sumN K (fun e => K.neg (h e)) n = K.neg (QBinom.sumN K h n)
  | 0 => by show K.zero = K.neg K.zero; lib_ring
  | n + 1 => by
    show K.add (QBinom.sumN K (fun e => K.neg (h e)) n) (K.neg (h n)) = K.neg (K.add (QBinom.sumN K h n) (h n))
    rw [neg_sum h n]; lib_ring

/-- Reversed termwise comparison: a e′ ≤ b e whenever e + e′ + 1 = p. -/
theorem rev_le : ∀ p (a b : Nat → R), (∀ e e', e + e' + 1 = p → O.le (a e') (b e)) →
    O.le (QBinom.sumN K a p) (QBinom.sumN K b p)
  | 0, _, _, _ => O.le_refl _
  | p + 1, a, b, h => by
    rw [shift K b p]
    have h0 : O.le (a p) (b 0) := h 0 p (by lib_nat)
    have ih := rev_le p a (fun e => b (e + 1)) (fun e e' he => h (e + 1) e' (by rw [← he]; lib_nat))
    have s := O.add_le_add _ _ _ _ ih h0
    exact O.le_trans _ _ _ s (N0Close.le_eq K O _ _ (by lib_ring))

def Ce (y : R) (j e : Nat) : R :=
  K.add (K.mul (VFourG.g K y (j + (2 * e + 1))) (VFourG.g K y (j + 1)))
    (K.neg (K.mul (VFourG.g K y (j + (2 * e + 1) + 1)) (VFourG.g K y j)))

def Ee (y : R) (j p e : Nat) : R :=
  K.add (K.mul (VFourG.g K y (j + 1 + 2 * e)) (VFourG.g K y (j + 1 + 2 * p)))
    (K.neg (K.mul (VFourG.g K y (j + 2 + 2 * e)) (VFourG.g K y (j + 2 * p))))

theorem pair (h1 : O.le K.zero K.one) (y : R) (hy0 : O.le K.zero y) (hy1 : O.le y K.one) (j p e e' : Nat)
    (he : e + e' + 1 = p) : O.le (K.neg (Ee K y j p e')) (Ce K y j e) := by
  subst he
  have m := VFourG.mirror K O h1 y hy0 hy1 j (2 * e' + 1) (2 * e + 1)
  unfold Ee
  rw [show j + 1 + 2 * e' = j + (2 * e' + 1) by lib_nat, show j + 2 + 2 * e' = j + (2 * e' + 1) + 1 by lib_nat,
    show j + 1 + 2 * (e + e' + 1) = j + (2 * e' + 1) + (2 * e + 1) + 1 by lib_nat,
    show j + 2 * (e + e' + 1) = j + (2 * e' + 1) + (2 * e + 1) by lib_nat]
  exact O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by lib_ring)) m

theorem ce_nn (h1 : O.le K.zero K.one) (y : R) (hy0 : O.le K.zero y) (hy1 : O.le y K.one) (j p : Nat) :
    O.le K.zero (K.add (QBinom.sumN K (Ce K y j) p) (QBinom.sumN K (Ee K y j p) p)) := by
  have r := rev_le K O p (fun e' => K.neg (Ee K y j p e')) (Ce K y j) (fun e e' he => pair K O h1 y hy0 hy1 j p e e' he)
  rw [neg_sum K (Ee K y j p) p] at r
  exact O.le_trans _ _ _ (AltSum.le_sub K O _ _ r) (N0Close.le_eq K O _ _ (by lib_ring))

end VSum

#print axioms VSum.shift
#print axioms VSum.neg_sum
#print axioms VSum.rev_le
#print axioms VSum.pair
#print axioms VSum.ce_nn
