/-
  bsd/CongruentPoints1157.lean — T39 goal G901: points for congruent curves in 230201–230400 with Tunnell A = 2B
  (n = 230205, 230214, 230215, 230230, 230253, 230262, 230282, 230294, 230295, 230394, 230395), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1157
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (230205, true, 89854029969, 490, 21235653201832047),
   (230214, true, 8203133755749409, 165416, 475918736192075490605135),
   (230215, true, 2264225, 1, 3389400300),
   (230230, true, 7413406, 5, 12721404696),
   (230253, true, 352947, 1, 158918760),
   (230262, false, 1411344, 5, 6630059304),
   (230282, false, 1192464, 5, 6150360216),
   (230294, true, 179683673, 22, 1889165211843),
   (230295, false, 389376, 5, 3584376432),
   (230394, true, 8009868, 1, 22659916572),
   (230395, true, 255600, 1, 55955100)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints1157

#print axioms CongruentPoints1157.on_curve
#print axioms CongruentPoints1157.indep
#print axioms CongruentPoints1157.count
