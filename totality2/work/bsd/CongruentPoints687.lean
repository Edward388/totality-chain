/-
  bsd/CongruentPoints687.lean — T39 goal G840: points for congruent curves in 136201–136400 with Tunnell A = 2B
  (n = 136213, 136218, 136234, 136255, 136266, 136271, 136290, 136293, 136329, 136370), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints687
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (136213, true, 147987, 1, 22252860),
   (136218, true, 212268, 1, 75004020),
   (136234, true, 23043008, 13, 4545233328),
   (136255, false, 99225, 1, 29414700),
   (136266, true, 39676117, 17, 30431581739),
   (136271, true, 615573622225, 1141, 462477462570246780),
   (136290, false, 54150, 1, 29104200),
   (136293, true, 11305982578969, 3530, 37584301270619696203),
   (136329, true, 213627543, 1, 3122380168488),
   (136370, true, 143052130, 3, 1710903474800)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints687

#print axioms CongruentPoints687.on_curve
#print axioms CongruentPoints687.indep
#print axioms CongruentPoints687.count
