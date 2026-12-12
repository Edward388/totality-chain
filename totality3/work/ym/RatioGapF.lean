/-
  ym/RatioGapF — T45C-g1 step 52 (the normalised bound at one truncation order): the ordered-ring core that combines
  the clustering bound of ym/GapWilsonZ with the lower bound of ym/Z1Low and the smallness of the identification
  error T (ym/TruncErr):
      |2 W_d| ≤ B Z_1² + 2(4AT + 2T²),  |Z_1| ≤ A,  |W_1 − Z_1| ≤ T ≤ δ ≤ 1,  μ + δ ≤ m_n ≤ Z_1,  δ C ≤ ε μ²
      ⇒ |2 W_d| ≤ (B + ε) W_1²,
  C = B(2(A + 1) + 1) + 2(4A + 2) (ym/RatioGap.small_suff).
    final_core    the implication above
-/
import ym.RatioGap

namespace RatioGapF

open YMChain TMZ RatioGap

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- **the normalised clustering bound** -/
theorem final_core (A B ε δ μ T W1 Z1 X mn : R) (hA : O.le K.zero A) (hB : O.le K.zero B) (hε : O.le K.zero ε)
    (hT : O.le K.zero T) (hTδ : O.le T δ) (hδ1 : O.le δ K.one) (hμ : O.le K.zero μ)
    (hμm : O.le (K.add μ δ) mn) (hZlow : O.le mn Z1)
    (z1 : AbsLe K O A Z1) (d1 : AbsLe K O T (K.add W1 (K.neg Z1)))
    (hC : O.le (K.mul δ (K.add (K.mul B (K.add (K.mul (K.add K.one K.one) (K.add A K.one)) K.one))
        (K.mul (K.add K.one K.one) (K.add (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) A) (K.add K.one K.one)))))
      (K.mul ε (K.mul μ μ)))
    (g : AbsLe K O (K.add (K.mul B (K.mul Z1 Z1))
        (K.add (K.add (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.mul A T)) (K.mul (K.add K.one K.one) (K.mul T T)))
          (K.add (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.mul A T)) (K.mul (K.add K.one K.one) (K.mul T T))))) X) :
    AbsLe K O (K.mul (K.add B ε) (K.mul W1 W1)) X := by
  have hδ : O.le K.zero δ := O.le_trans _ _ _ hT hTδ
  have hmn : O.le K.zero mn := O.le_trans _ _ _ (nn_add K O _ _ hμ hδ) hμm
  have hZ : O.le K.zero Z1 := O.le_trans _ _ _ hmn hZlow
  have hμW : O.le μ W1 := le_of_sub K O _ _ (nn_eq K O _ _ (by lib_ring)
    (nn_add K O _ _ (nn_add K O _ _ (nn_add K O _ _ (nn_sub_of_le K O _ _ hZlow) (nn_sub_of_le K O _ _ hμm))
      (nn_sub_of_le K O _ _ hTδ)) d1.1))
  have hW : O.le K.zero W1 := O.le_trans _ _ _ hμ hμW
  have hWA : O.le W1 (K.add A K.one) := le_of_sub K O _ _ (nn_eq K O _ _ (by lib_ring)
    (nn_add K O _ _ (nn_add K O _ _ (nn_add K O _ _ z1.2 d1.2) (nn_sub_of_le K O _ _ hTδ)) (nn_sub_of_le K O _ _ hδ1)))
  have hs := small_suff K O A B ε δ μ T W1 hA hB hε hT hTδ hδ1 hμ hμW hWA hC
  have hs' : O.le (K.add (K.mul B (K.add (K.mul (K.add K.one K.one) (K.mul W1 T)) (K.mul T T)))
      (K.add (K.add (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.mul A T)) (K.mul (K.add K.one K.one) (K.mul T T)))
        (K.add (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.mul A T)) (K.mul (K.add K.one K.one) (K.mul T T)))))
      (K.mul ε (K.mul W1 W1)) :=
    le_of_sub K O _ _ (nn_eq K O _ _ (by lib_ring) (nn_sub_of_le K O _ _ hs))
  exact ratio_core K O B ε T W1 Z1 _ X hB hT hW hZ d1 g hs'

end RatioGapF

#print axioms RatioGapF.final_core
