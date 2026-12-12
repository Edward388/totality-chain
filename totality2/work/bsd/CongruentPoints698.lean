/-
  bsd/CongruentPoints698.lean — T39 goal G841: points for congruent curves in 138401–138600 with Tunnell A = 2B
  (n = 138409, 138414, 138418, 138421, 138455, 138470, 138477, 138481, 138491, 138507, 138530, 138539, 138565, 138567, 138570, 138574), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints698
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (138409, true, 3237541666489, 4020, 4211573758810548013),
   (138414, false, 76653204, 35, 1324144536156),
   (138418, true, 48945618, 1, 342427778160),
   (138421, false, 1420864, 5, 3761204616),
   (138455, true, 7315305289107231025, 162602, 19785572830782872704350655425),
   (138470, false, 824464, 13, 21235307016),
   (138477, true, 487227, 1, 326067300),
   (138481, true, 167281, 1, 38380560),
   (138491, true, 32632853, 7, 182340516072),
   (138507, true, 119318430625, 112, 41211199166690575),
   (138530, true, 274150870, 17, 4490591250600),
   (138539, false, 96100, 1, 30934590),
   (138565, false, 8003840, 9, 22260487600),
   (138567, true, 166617, 1, 37766520),
   (138570, false, 16434150, 11, 13475804400),
   (138574, true, 13234176, 7, 41324403840)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 16 := rfl

end CongruentPoints698

#print axioms CongruentPoints698.on_curve
#print axioms CongruentPoints698.indep
#print axioms CongruentPoints698.count
