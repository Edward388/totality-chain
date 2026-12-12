/-
  bsd/CongruentPoints76.lean — T39 goal G130: points for congruent curves in 14001–14200 with Tunnell A = 2B
  (n = 14003, 14007, 14030, 14035, 14061, 14070, 14089, 14091, 14093, 14110, 14111, 14119, 14126, 14133, 14151, 14154, 14170, 14186, 14190), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints76
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (14003, true, 444411, 5, 182504784),
   (14007, true, 525625, 3, 369955900),
   (14030, true, 258092739520225, 132818, 1175802310414840866225),
   (14035, true, 53235, 1, 11848200),
   (14061, true, 34262733981, 589, 6277493448423540),
   (14070, true, 314230, 1, 175968800),
   (14089, true, 50061387025, 1692, 6634449957088135),
   (14091, true, 226043125, 107, 2380469191100),
   (14093, true, 7010545441, 390, 558874366124489),
   (14110, true, 585565, 1, 447957225),
   (14111, true, 22422367081, 836, 3015343205721525),
   (14119, false, 26918647, 71, 341843151552),
   (14126, true, 70574, 1, 18369120),
   (14133, false, 112896, 5, 112493808),
   (14151, true, 1333491289, 245, 37537899780212),
   (14154, true, 4769898, 1, 10417457232),
   (14170, true, 16250, 1, 1014000),
   (14186, true, 1116225, 4, 1154670495),
   (14190, true, 18150, 1, 1524600)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 19 := rfl

end CongruentPoints76

#print axioms CongruentPoints76.on_curve
#print axioms CongruentPoints76.indep
#print axioms CongruentPoints76.count
