/-
  ym/R2a7Asm — T45, G56e-4b5 [T1] (R2a-7): the K = 3 Boole step with an absolute remainder bound.
  If |Δ⁴G_i| ≤ a_i, Σ_{i<n} a_i ≤ B, the end term (−1)^n·endT_n ≤ E and B + E + 2G_1 ≤ 11G_1 − 5G_2 + G_3, then
      2·G_1 ≤ 8·Alt_n(ΔG)          (BooleHead3.head3 + AltAbs.alt_abs).
  Lean 4 core only, no axioms.
-/
import ym.BooleHead3
import ym.AltAbs
import ym.ConeGap
import ym.N0Close

namespace R2a7Asm

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem t1_of (G a : Nat → R) (hG0 : G 0 = K.zero) (B E : R) (n : Nat)
    (hlo : ∀ i, O.le (K.neg (a i)) (BooleAlt.dltK K (BooleAlt.dlt K G) 3 i))
    (hhi : ∀ i, O.le (BooleAlt.dltK K (BooleAlt.dlt K G) 3 i) (a i))
    (hB : O.le (QBinom.sumN K a n) B)
    (hE : O.le (K.mul (AltSplit.sgn K n) (BooleHead3.endT K G n)) E)
    (hH : O.le (K.add (K.add B E) (K.mul (cN K 2) (G 1)))
      (K.add (K.add (K.mul (cN K 11) (G 1)) (K.neg (K.mul (cN K 5) (G 2)))) (G 3))) :
    O.le (K.mul (cN K 2) (G 1)) (K.mul (cN K 8) (BooleAlt.alt K (BooleAlt.dlt K G) n)) := by
  rw [BooleHead3.head3 K G hG0 n]
  have hA := (AltAbs.alt_abs K O _ a hlo hhi n).2
  generalize K.add (K.add (K.mul (cN K 11) (G 1)) (K.neg (K.mul (cN K 5) (G 2)))) (G 3) = X at hH ⊢
  generalize K.mul (AltSplit.sgn K n) (BooleHead3.endT K G n) = s at hE ⊢
  generalize BooleAlt.alt K (BooleAlt.dltK K (BooleAlt.dlt K G) 3) n = r at hA ⊢
  generalize QBinom.sumN K a n = sa at hA hB
  generalize K.mul (cN K 2) (G 1) = g at hH ⊢
  have hsr : O.le (K.add s r) (K.add E B) := O.add_le_add _ _ _ _ hE (O.le_trans _ _ _ hA hB)
  have k := O.add_le_add _ _ _ _ hH (ConeGap.neg_le K O _ _ hsr)
  exact O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by lib_ring))
    (O.le_trans _ _ _ k (N0Close.le_eq K O _ _ (by lib_ring)))

end R2a7Asm

#print axioms R2a7Asm.t1_of
