/-
  lib/VarSumLe.lean — T46 shared library: bounds for the spread of a sum (ordered ring, no sign conditions).

    cov2_le       2 covPair ≤ pairSq x + pairSq y
    pairSq_sum_le pairSq (x + y) ≤ 2 (pairSq x + pairSq y)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.VarSum
import lib.Esym2Var

namespace LibVarSumLe
open DetChain LibRing YMChain LibPascalLC LibCovId LibPsumVar

variable {R : Type} (K : CRing R) (O : ORing K)

theorem cov2_le (l : List (R × R)) :
    O.le (K.add (covPair K l) (covPair K l)) (K.add (pairSq K (l.map Prod.fst)) (pairSq K (l.map Prod.snd))) := by
  have h := LibEsym2Var.pairSq_nn K O (l.map (fun p => sub K p.1 p.2))
  rw [LibVarSum.pairSq_diff K l] at h
  exact congr_le K O (by lib_ring) (by lib_ring)
    (O.add_le_add _ _ _ _ h (O.le_refl (K.add (covPair K l) (covPair K l))))

theorem pairSq_sum_le (l : List (R × R)) :
    O.le (pairSq K (l.map (fun p => K.add p.1 p.2)))
      (K.add (K.add (pairSq K (l.map Prod.fst)) (pairSq K (l.map Prod.snd)))
        (K.add (pairSq K (l.map Prod.fst)) (pairSq K (l.map Prod.snd)))) := by
  rw [LibVarSum.pairSq_sum K l]
  exact O.add_le_add _ _ _ _ (O.le_refl _) (cov2_le K O l)

end LibVarSumLe

#print axioms LibVarSumLe.cov2_le
#print axioms LibVarSumLe.pairSq_sum_le
