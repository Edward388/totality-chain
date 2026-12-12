/-
  stmt/clay/HaarOKSU2 — T45C-c: the cell HaarSU2Cell, i.e. HaarOK SU2 haarSU2: the S3 moment functional of the T45
  statement is a Haar integral of SU(2) in the sense of stmt/clay/GaugeGrp (congruence, linearity, support on the
  SU(2) ideal, normalisation, positivity on sums of squares, left and right invariance modulo the ideal).
  Assembled from HaarLin (add, smul, norm), MPIdent (congr), SuppSU2 (supp), HaarPos (pos), HaarInv (left, right).
  Lean 4 core only, no axioms.
-/
import stmt.clay.SuppSU2
import stmt.clay.HaarPos
import stmt.clay.HaarInv

namespace Open.YangMillsC.HaarOKSU2

open LibRat Open.YangMills Open.YangMillsC

/-- **T45C-c: haarSU2 is a Haar integral of SU(2)** -/
theorem haar_ok : HaarOK SU2 haarSU2 :=
  { congr := MPIdent.haar_congr
    add := HaarLin.haar_add
    smul := HaarLin.haar_smul
    supp := SuppSU2.haar_supp
    norm := HaarLin.haar_norm
    pos := HaarPos.haar_pos
    left := HaarInv.haar_left
    right := HaarInv.haar_right }

/-- the cell T45C-c of stmt/clay/HaarSU2 -/
theorem haar_cell : HaarSU2Cell := haar_ok

end Open.YangMillsC.HaarOKSU2

#print axioms Open.YangMillsC.HaarOKSU2.haar_ok
#print axioms Open.YangMillsC.HaarOKSU2.haar_cell
