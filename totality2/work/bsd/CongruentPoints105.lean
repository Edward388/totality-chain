/-
  bsd/CongruentPoints105.lean — T39 goal G163: points for congruent curves in 19801–20000 with Tunnell A = 2B
  (n = 19805, 19810, 19822, 19829, 19830, 19853, 19866, 19870, 19873, 19878, 19885, 19895, 19910, 19939, 19947, 19981, 19995, 19999), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints105
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (19805, false, 2427364, 13, 3590375166),
   (19810, true, 259210, 3, 95795000),
   (19822, true, 3706714, 5, 7072410312),
   (19829, true, 239730556, 105, 1523218364954),
   (19830, true, 19845, 1, 108675),
   (19853, true, 2847673125025, 6314, 4616125139023106295),
   (19866, true, 63525, 1, 15207885),
   (19870, false, 7220, 3, 15182900),
   (19873, true, 21025, 1, 995280),
   (19878, true, 142572, 1, 53307540),
   (19885, false, 2452356, 13, 3598171578),
   (19895, false, 2975625, 13, 2700280500),
   (19910, true, 36037100, 37, 141517691700),
   (19939, true, 1934019947190868849, 1661754, 2688532896617648144007355295),
   (19947, false, 14400, 1, 1656360),
   (19981, false, 215296, 5, 209146608),
   (19995, true, 83205, 1, 23297400),
   (19999, false, 5887, 1, 1466472)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 18 := rfl

end CongruentPoints105

#print axioms CongruentPoints105.on_curve
#print axioms CongruentPoints105.indep
#print axioms CongruentPoints105.count
