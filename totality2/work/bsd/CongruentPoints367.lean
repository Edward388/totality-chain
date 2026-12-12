/-
  bsd/CongruentPoints367.lean — T39 goal G530: points for congruent curves in 72201–72400 with Tunnell A = 2B
  (n = 72215, 72230, 72239, 72242, 72254, 72286, 72289, 72294, 72295, 72327, 72330, 72335, 72345, 72354, 72355, 72365, 72367, 72381, 72390), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints367
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (72215, true, 19567813225, 511, 731137142125200),
   (72230, false, 1154719, 4, 50634129),
   (72239, true, 57705855094969, 2086, 438352389008354235045),
   (72242, false, 4198400, 33, 160968256640),
   (72254, true, 2286667181929, 1740, 3441976985444244533),
   (72286, true, 260642, 1, 127845984),
   (72289, true, 80063, 1, 9737832),
   (72294, true, 295788, 1, 155989548),
   (72295, true, 193733899855, 1441, 53902108385527500),
   (72327, false, 44100, 1, 12038670),
   (72330, true, 99405, 1, 21498975),
   (72335, true, 395641, 2, 169729989),
   (72345, true, 105625, 1, 25012000),
   (72354, false, 3198348275, 579, 1359796481006255),
   (72355, true, 2387788225, 108, 109148300919775),
   (72365, true, 82659783412761025, 357418, 23616105132206147514999225),
   (72367, true, 2619904225, 41, 133955161179840),
   (72381, true, 165669, 1, 60655140),
   (72390, true, 22179840, 17, 34694121600)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 19 := rfl

end CongruentPoints367

#print axioms CongruentPoints367.on_curve
#print axioms CongruentPoints367.indep
#print axioms CongruentPoints367.count
