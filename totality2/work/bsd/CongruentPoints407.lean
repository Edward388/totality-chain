/-
  bsd/CongruentPoints407.lean — T39 goal G621: points for congruent curves in 80201–80400 with Tunnell A = 2B
  (n = 80201, 80234, 80274, 80290, 80294, 80295, 80319, 80321, 80322, 80366, 80373), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints407
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (80201, true, 172599689889, 455, 71374191343251588),
   (80234, true, 629442, 1, 495309144),
   (80274, false, 17408, 1, 10339264),
   (80290, true, 823690, 3, 358807400),
   (80294, false, 191558, 7, 1719942624),
   (80295, true, 1621959, 1, 2063131848),
   (80319, true, 124119407710321, 14103, 1371299358398920355960),
   (80321, false, 2734479, 7, 4680838800),
   (80322, true, 151930067025, 932, 52606063712089305),
   (80366, true, 448448, 1, 295447152),
   (80373, true, 10485793, 4, 33698544335)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints407

#print axioms CongruentPoints407.on_curve
#print axioms CongruentPoints407.indep
#print axioms CongruentPoints407.count
