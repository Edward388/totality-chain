/-
  bsd/CongruentPoints363.lean — T39 goal G517: points for congruent curves in 71401–71600 with Tunnell A = 2B
  (n = 71435, 71438, 71446, 71465, 71466, 71470, 71479, 71490, 71495, 71517, 71526, 71545, 71554, 71565, 71571), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints363
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (71435, true, 479115, 1, 327927600),
   (71438, true, 309488, 1, 167523720),
   (71446, false, 494018, 3, 289297736),
   (71465, false, 4225, 1, 4637100),
   (71466, true, 10012722, 11, 15971765544),
   (71470, true, 663439678211344225, 1231958, 533111963119612677853272975),
   (71479, true, 198292980601, 791, 86024909559881160),
   (71490, true, 126960, 1, 37384200),
   (71495, false, 1597696, 5, 1012839408),
   (71517, true, 73328764, 15, 612625158838),
   (71526, true, 16907695518, 367, 1806713056266552),
   (71545, true, 3045025, 4, 4923805425),
   (71554, true, 1565942, 1, 1957535496),
   (71565, false, 71389760, 43, 941363563400),
   (71571, false, 69696, 1, 4296600)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 15 := rfl

end CongruentPoints363

#print axioms CongruentPoints363.on_curve
#print axioms CongruentPoints363.indep
#print axioms CongruentPoints363.count
