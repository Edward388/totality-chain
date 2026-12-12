/-
  bsd/CongruentPoints307.lean — T39 goal G382: points for congruent curves in 60201–60400 with Tunnell A = 2B
  (n = 60214, 60229, 60294, 60346, 60347, 60367, 60385), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints307
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (60214, true, 129514, 1, 41265840),
   (60229, false, 44100, 1, 8614410),
   (60294, true, 62400, 1, 4015440),
   (60346, true, 77077, 1, 13312299),
   (60347, false, 27916063, 764, 186109846424145),
   (60367, true, 1323297, 4, 1040543055),
   (60385, true, 181753005625, 519, 77174944241673500)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 7 := rfl

end CongruentPoints307

#print axioms CongruentPoints307.on_curve
#print axioms CongruentPoints307.indep
#print axioms CongruentPoints307.count
