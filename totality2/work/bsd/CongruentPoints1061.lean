/-
  bsd/CongruentPoints1061.lean — T39 goal G891: points for congruent curves in 211001–211200 with Tunnell A = 2B
  (n = 211002, 211021, 211055, 211057, 211085, 211166, 211189, 211191), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1061
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (211002, false, 7692261588, 241, 836745842839500),
   (211021, true, 7525546752529, 4770, 15897022269975221167),
   (211055, true, 284089, 1, 101357412),
   (211057, true, 54282010225, 261, 12195216099636940),
   (211085, true, 5296291, 5, 1035998964),
   (211166, false, 5276851, 5, 357854607),
   (211189, false, 1390212, 7, 12090744282),
   (211191, true, 2948089, 2, 4849606405)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 8 := rfl

end CongruentPoints1061

#print axioms CongruentPoints1061.on_curve
#print axioms CongruentPoints1061.indep
#print axioms CongruentPoints1061.count
