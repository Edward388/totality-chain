/-
  bsd/CongruentPoints45.lean — T39 goal G99: points for congruent curves in 8201–8400 with Tunnell A = 2B
  (n = 8229, 8234, 8241, 8255, 8258, 8294, 8295, 8301, 8310, 8313, 8319, 8335, 8342, 8354, 8357, 8358, 8366, 8385, 8393, 8398), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints45
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (8229, true, 5069582401, 762, 120627186646265),
   (8234, true, 576738, 7, 312976488),
   (8241, true, 1413721, 13, 288594080),
   (8255, true, 124388806738729, 107519, 889835451775948593708),
   (8258, true, 9427006609, 1020, 376695741065273),
   (8294, true, 142129, 4, 19187415),
   (8295, true, 213616, 5, 23690836),
   (8301, false, 363, 1, 158004),
   (8310, false, 561690, 13, 964684800),
   (8313, true, 4065057, 19, 5528477520),
   (8319, false, 173080367, 252, 6566588040473),
   (8335, true, 719580625, 267, 10887447191500),
   (8342, true, 322023025, 186, 2563621820695),
   (8354, false, 2304, 1, 385440),
   (8357, false, 255635972, 423, 23555970573850),
   (8358, false, 12877350, 103, 314819194320),
   (8366, true, 198025, 2, 86853765),
   (8385, true, 42025, 1, 8441900),
   (8393, false, 2140369, 25, 7006441596),
   (8398, true, 1855958, 11, 2115792120)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 20 := rfl

end CongruentPoints45

#print axioms CongruentPoints45.on_curve
#print axioms CongruentPoints45.indep
#print axioms CongruentPoints45.count
