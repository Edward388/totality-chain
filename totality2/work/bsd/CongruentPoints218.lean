/-
  bsd/CongruentPoints218.lean — T39 goal G285: points for congruent curves in 42401–42600 with Tunnell A = 2B
  (n = 42401, 42406, 42458, 42486, 42490, 42501, 42510, 42521, 42529, 42573, 42590, 42593, 42594), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints218
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (42401, false, 19600, 1, 5263860),
   (42406, true, 34582093, 17, 190166929407),
   (42458, true, 65533, 1, 12778935),
   (42486, true, 46818, 1, 4255848),
   (42490, false, 13690, 1, 4706400),
   (42501, false, 15123, 1, 4884516),
   (42510, true, 29489850, 11, 157688458200),
   (42521, false, 367236, 5, 604531662),
   (42529, true, 22106039761, 697, 1168837625679360),
   (42573, true, 43125, 1, 1428300),
   (42590, false, 15210, 1, 4906200),
   (42593, false, 808168559, 600, 435298976029511),
   (42594, true, 565068, 1, 423558828)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints218

#print axioms CongruentPoints218.on_curve
#print axioms CongruentPoints218.indep
#print axioms CongruentPoints218.count
