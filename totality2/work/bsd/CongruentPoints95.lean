/-
  bsd/CongruentPoints95.lean — T39 goal G151: points for congruent curves in 17801–18000 with Tunnell A = 2B
  (n = 17803, 17810, 17841, 17843, 17855, 17886, 17906, 17935, 17949, 17953, 17958, 17963, 17974, 17985), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints95
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (17803, false, 456475, 7, 502252080),
   (17810, true, 1221025, 2, 1346934225),
   (17841, false, 467856, 29, 10257937740),
   (17843, false, 4900, 1, 1200990),
   (17855, true, 63760225, 2, 509125077225),
   (17886, false, 801867, 19, 5737153653),
   (17906, true, 21294, 1, 1681680),
   (17935, true, 395641, 3, 227204864),
   (17949, true, 4222053525, 299, 253751301611640),
   (17953, true, 9009129424003804225, 1588806, 27040750696344064433242387015),
   (17958, true, 133225, 2, 40953365),
   (17963, true, 4173948, 11, 7280060970),
   (17974, false, 15842, 3, 20262808),
   (17985, true, 297025, 1, 161581600)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints95

#print axioms CongruentPoints95.on_curve
#print axioms CongruentPoints95.indep
#print axioms CongruentPoints95.count
