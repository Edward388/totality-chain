/-
  bsd/CongruentPoints240.lean — T39 goal G310: points for congruent curves in 46801–47000 with Tunnell A = 2B
  (n = 46805, 46806, 46815, 46830, 46833, 46870, 46878, 46886, 46938, 46947, 46961, 46979), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints240
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (46805, true, 52371, 1, 5376756),
   (46806, true, 172782743749225, 53212, 1457172982465371623755),
   (46815, false, 439569, 5, 719150796),
   (46830, true, 112094670, 17, 1178117881200),
   (46833, false, 4643904, 625, 39423358179144),
   (46870, true, 83205, 1, 19830525),
   (46878, true, 35749662, 23, 153963285840),
   (46886, false, 48878434, 95, 2938543568136),
   (46938, true, 42456007725, 949, 812677211666865),
   (46947, false, 1083603, 7, 2112322680),
   (46961, false, 6722671, 20, 45478486983),
   (46979, false, 444026975, 216, 45228942457615)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints240

#print axioms CongruentPoints240.on_curve
#print axioms CongruentPoints240.indep
#print axioms CongruentPoints240.count
