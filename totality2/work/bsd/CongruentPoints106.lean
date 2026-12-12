/-
  bsd/CongruentPoints106.lean — T39 goal G165: points for congruent curves in 20001–20200 with Tunnell A = 2B
  (n = 20001, 20002, 20005, 20009, 20022, 20026, 20033, 20046, 20055, 20066, 20105, 20113, 20118, 20119, 20130, 20131, 20137, 20155, 20157, 20162, 20166, 20174, 20190, 20191), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints106
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (20001, true, 3540177, 7, 6400640016),
   (20002, false, 400, 1, 399960),
   (20005, false, 19600, 1, 560700),
   (20009, true, 180625, 3, 5953400),
   (20022, true, 11846350, 23, 18262333160),
   (20026, true, 786258, 1, 696958152),
   (20033, true, 34983, 1, 5364060),
   (20046, true, 15455466, 23, 44202632760),
   (20055, false, 45185280, 67, 523416020400),
   (20066, true, 1825216, 7, 2077504080),
   (20105, true, 11435631118921, 23718, 5717879482054899581),
   (20113, true, 18640849425025, 2471, 80480214024539741280),
   (20118, true, 332682, 1, 191535120),
   (20119, false, 147666321, 247, 14807279034900),
   (20130, true, 83205, 1, 23287725),
   (20131, true, 1200276025, 244, 2249051647635),
   (20137, false, 374544, 5, 205866396),
   (20155, true, 390625, 2, 238884375),
   (20157, true, 11916147, 23, 18361748160),
   (20162, false, 3600, 1, 1190280),
   (20166, false, 3607298, 113, 489018220424),
   (20174, true, 8848917, 19, 14951876709),
   (20190, false, 14959446, 53, 211585759992),
   (20191, true, 155444266417441, 86651, 428234750765864421780)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 24 := rfl

end CongruentPoints106

#print axioms CongruentPoints106.on_curve
#print axioms CongruentPoints106.indep
#print axioms CongruentPoints106.count
