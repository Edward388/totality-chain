/-
  bsd/CongruentPoints342.lean — T39 goal G452: points for congruent curves in 67201–67400 with Tunnell A = 2B
  (n = 67202, 67209, 67210, 67235, 67279, 67303, 67306, 67319, 67331, 67355, 67373, 67385, 67390, 67398), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints342
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (67202, false, 18204578, 17, 28869793680),
   (67209, true, 764841, 1, 666305640),
   (67210, true, 1922206, 3, 2529623096),
   (67235, true, 428485, 1, 277006500),
   (67279, true, 26181079395025, 19722, 4126214155555746865),
   (67303, true, 59976126208, 19, 14688166332815760),
   (67306, true, 28333417, 18, 96289002901),
   (67319, true, 743932, 3, 372337966),
   (67331, true, 49119703017025, 18156, 307109179996109181665),
   (67355, true, 14357072041, 282, 1596073065252211),
   (67373, false, 102884, 25, 13506366414),
   (67385, true, 7101716218565761, 78001, 597475455130018531031316),
   (67390, true, 1215401227386025, 14328, 42369307811478366296725),
   (67398, true, 39784896, 5, 250719148944)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints342

#print axioms CongruentPoints342.on_curve
#print axioms CongruentPoints342.indep
#print axioms CongruentPoints342.count
