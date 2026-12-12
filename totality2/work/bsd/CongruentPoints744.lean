/-
  bsd/CongruentPoints744.lean — T39 goal G845: points for congruent curves in 147601–147800 with Tunnell A = 2B
  (n = 147611, 147617, 147630, 147658, 147682, 147721, 147729, 147730, 147742, 147777, 147791), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints744
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (147611, false, 6284288, 93, 3200423112224),
   (147617, true, 578619458957500801, 760305, 435326110140980816890280576),
   (147630, true, 189525, 1, 51740325),
   (147658, false, 36624159, 40, 1412468231889),
   (147682, true, 1696482, 1, 2201263680),
   (147721, true, 1330672, 3, 64711556),
   (147729, true, 160189851228, 767, 53858166324856938),
   (147730, true, 148720, 1, 6606600),
   (147742, true, 4799780059398025, 114818, 303921876451659628835205),
   (147777, false, 203391, 5, 1663617852),
   (147791, false, 271663, 8, 4927924071)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints744

#print axioms CongruentPoints744.on_curve
#print axioms CongruentPoints744.indep
#print axioms CongruentPoints744.count
