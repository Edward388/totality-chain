/-
  bsd/CongruentPoints127.lean — T39 goal G186: points for congruent curves in 24201–24400 with Tunnell A = 2B
  (n = 24211, 24230, 24245, 24269, 24295, 24297, 24301, 24305, 24310, 24313, 24335, 24361, 24366, 24385, 24386, 24395), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints127
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (24211, false, 20339, 1, 1873080),
   (24230, false, 16820, 7, 153963900),
   (24245, false, 23716, 1, 775698),
   (24269, false, 16407727, 88, 758368046247),
   (24295, true, 198475397340373729, 545475, 88363269094934265354358192),
   (24297, false, 275625, 13, 2150889300),
   (24301, false, 38690251, 49, 271657618980),
   (24305, true, 477204025, 62, 10222778763675),
   (24310, true, 67626, 1, 16410576),
   (24313, true, 6153618025, 329, 436350003112920),
   (24335, true, 2062698185, 22, 93679906692675),
   (24361, false, 518400, 13, 2940653520),
   (24366, true, 4163052, 13, 1248258276),
   (24385, true, 202385022511681, 61893, 2554140170733047941004),
   (24386, false, 2396304, 17, 10259602200),
   (24395, true, 1050625, 6, 591081625)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 16 := rfl

end CongruentPoints127

#print axioms CongruentPoints127.on_curve
#print axioms CongruentPoints127.indep
#print axioms CongruentPoints127.count
