/-
  bsd/CongruentPoints766.lean — T39 goal G848: points for congruent curves in 152001–152200 with Tunnell A = 2B
  (n = 152009, 152031, 152051, 152086, 152095, 152098, 152106, 152107, 152133, 152134, 152191), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints766
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (152009, true, 302588, 1, 143920062),
   (152031, true, 47209294729, 45, 10257275821010192),
   (152051, true, 4717079761, 6, 323973536934385),
   (152086, false, 74564182, 23, 260908375728),
   (152095, false, 116964, 1, 33250266),
   (152098, true, 1207867832798449, 9230, 41976297744335757434793),
   (152106, true, 225900, 1, 79381260),
   (152107, true, 8069293, 7, 8784298020),
   (152133, true, 23915076025, 22, 3698329402256795),
   (152134, false, 3579664, 5, 2431405416),
   (152191, true, 37978094793769, 7745, 227182730558764728228)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints766

#print axioms CongruentPoints766.on_curve
#print axioms CongruentPoints766.indep
#print axioms CongruentPoints766.count
