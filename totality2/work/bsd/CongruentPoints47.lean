/-
  bsd/CongruentPoints47.lean — T39 goal G101: points for congruent curves in 8601–8800 with Tunnell A = 2B
  (n = 8601, 8607, 8609, 8621, 8638, 8639, 8645, 8646, 8653, 8663, 8669, 8671, 8690, 8695, 8701, 8705, 8710, 8729, 8742, 8751, 8762, 8774, 8786, 8790, 8798), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints47
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (8601, true, 15228, 1, 1550718),
   (8607, true, 1299657, 1, 1481608980),
   (8609, true, 88976327521, 287, 26539816866488640),
   (8621, false, 7195797, 41, 33743621268),
   (8638, false, 94864, 5, 59751384),
   (8639, true, 33925277860681, 39886, 180657931294741615875),
   (8645, true, 92278459, 67, 804243333348),
   (8646, false, 4802, 1, 498232),
   (8653, true, 24743089093, 9, 3892072111528060),
   (8663, true, 93799225, 103, 181609788360),
   (8669, true, 1852410827089, 7990, 2406043552905162063),
   (8671, true, 15548, 1, 1609218),
   (8690, true, 21403690, 9, 98968731400),
   (8695, true, 1151329, 7, 1147676508),
   (8701, true, 13552, 1, 1209516),
   (8705, false, 108900, 29, 2415631350),
   (8710, true, 31874845990, 231, 5690179537546400),
   (8729, true, 12943, 1, 1087212),
   (8742, false, 71040468, 223, 3614897465460),
   (8751, false, 324, 1, 157410),
   (8762, false, 234650, 7, 174164640),
   (8774, false, 7233138, 59, 79805232936),
   (8786, true, 22898, 1, 3199728),
   (8790, false, 1192464, 53, 26931229416),
   (8798, true, 3286053, 17, 3773484195)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 25 := rfl

end CongruentPoints47

#print axioms CongruentPoints47.on_curve
#print axioms CongruentPoints47.indep
#print axioms CongruentPoints47.count
