/-
  bsd/CongruentPoints577.lean — T39 goal G786: points for congruent curves in 114201–114400 with Tunnell A = 2B
  (n = 114215, 114218, 114226, 114231, 114235, 114245, 114266, 114270, 114289, 114294, 114301, 114330, 114335, 114342, 114353, 114394, 114398), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints577
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (114215, true, 307431436225, 1599, 53284842446491700),
   (114218, false, 22209671, 30, 473006918483),
   (114226, true, 118098, 1, 10307088),
   (114231, true, 628849, 2, 342619615),
   (114235, true, 3907440, 1, 7720631100),
   (114245, false, 676, 1, 2970318),
   (114266, true, 6793298, 7, 10026907848),
   (114270, false, 8126355, 503, 82416862145025),
   (114289, false, 11005067407, 598, 4129132242020703),
   (114294, false, 257762, 3, 505584008),
   (114301, true, 14471699, 7, 50762733120),
   (114330, true, 21726030, 13, 46304782200),
   (114335, true, 426465, 1, 268304400),
   (114342, false, 10658, 1, 11753000),
   (114353, true, 334372952632509025, 1228298, 165625937451433196045039895),
   (114394, false, 206622423, 74, 8500479987531),
   (114398, true, 34443865024, 225, 6301448202745232)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 17 := rfl

end CongruentPoints577

#print axioms CongruentPoints577.on_curve
#print axioms CongruentPoints577.indep
#print axioms CongruentPoints577.count
