/-
  bsd/Rank2Cert89.lean — T39 cycle 439 (goal G156): rank ≥ 2 for 7 of the 11 congruent curves in 18401–18600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert89
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (18410, (true, 33892810, 39, 111168416800), (false, 647150, 19, 5321017800)),
   (18465, (false, 51282015, 79, 739036794600), (true, 13944047865, 362, 1621600421480325)),
   (18497, (true, 3045025, 11, 3602873580), (true, 262901481492169, 7695, 4262709936169114365572)),
   (18506, (true, 27702, 1, 3430944), (true, 96529804, 71, 243693216060)),
   (18530, (true, 297025, 4, 9801825), (true, 2608786, 3, 4205023984)),
   (18546, (true, 19602, 1, 888624), (false, 2441472, 47, 63899767008)),
   (18595, (true, 19845, 1, 976500), (true, 207175177225, 638, 94235935847981475))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 7 := rfl

end Rank2Cert89

#print axioms Rank2Cert89.on_curve
#print axioms Rank2Cert89.indep
#print axioms Rank2Cert89.count
