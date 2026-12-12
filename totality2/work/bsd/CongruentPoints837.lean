/-
  bsd/CongruentPoints837.lean — T39 goal G869: points for congruent curves in 166201–166400 with Tunnell A = 2B
  (n = 166206, 166262, 166279, 166281, 166285, 166294, 166313, 166335, 166362, 166393, 166394), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints837
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (166206, false, 179574, 5, 1759148424),
   (166262, false, 385442, 3, 897649640),
   (166279, true, 1077164543434225, 80427, 1919211890735476773280),
   (166281, true, 1661521, 3, 930451760),
   (166285, true, 186515, 1, 36485400),
   (166294, true, 44922294, 7, 296093003520),
   (166313, false, 198042327, 127, 37646605014480),
   (166335, true, 4285666225, 157, 81687241402300),
   (166362, false, 5320322, 41, 644929432840),
   (166393, true, 23894697229335409, 286715, 3028556922385240842104952),
   (166394, true, 188498, 1, 38453592)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints837

#print axioms CongruentPoints837.on_curve
#print axioms CongruentPoints837.indep
#print axioms CongruentPoints837.count
