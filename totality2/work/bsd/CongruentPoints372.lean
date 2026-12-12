/-
  bsd/CongruentPoints372.lean — T39 goal G545: points for congruent curves in 73201–73400 with Tunnell A = 2B
  (n = 73209, 73241, 73246, 73254, 73261, 73279, 73315, 73322, 73370, 73371, 73374, 73390), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints372
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (73209, true, 457263, 1, 305218188),
   (73241, true, 1958887, 1, 2739746016),
   (73246, false, 290228, 3, 318866444),
   (73254, true, 10279978, 11, 16694684272),
   (73261, true, 112789, 1, 28800540),
   (73279, true, 161733469921, 751, 62883365097110880),
   (73315, false, 996611, 15, 16437817088),
   (73322, true, 1714710122, 1, 71004531607680),
   (73370, true, 1928205, 1, 2675562975),
   (73371, false, 694083, 7, 2938854204),
   (73374, true, 1834854, 5, 58250808),
   (73390, false, 1608010, 11, 11074577400)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints372

#print axioms CongruentPoints372.on_curve
#print axioms CongruentPoints372.indep
#print axioms CongruentPoints372.count
