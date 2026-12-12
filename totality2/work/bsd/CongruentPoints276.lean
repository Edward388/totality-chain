/-
  bsd/CongruentPoints276.lean — T39 goal G349: points for congruent curves in 54001–54200 with Tunnell A = 2B
  (n = 54005, 54006, 54014, 54015, 54030, 54033, 54049, 54055, 54085, 54094, 54095, 54111, 54113, 54131, 54142, 54165, 54166, 54179), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints276
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (54005, false, 25205, 1, 7582800),
   (54006, true, 68136138841, 690, 16470522997292611),
   (54014, true, 2988850, 3, 5098406320),
   (54015, true, 151905625, 39, 1574784723500),
   (54030, true, 107569461630, 1019, 30102009433549200),
   (54033, true, 54208, 1, 1013320),
   (54049, true, 741529376641, 1103, 636030930386591040),
   (54055, true, 72360671695, 1119, 6883080930727300),
   (54085, true, 3478225, 8, 636515175),
   (54094, false, 85142150, 149, 11053498246680),
   (54095, true, 6751188873025, 11032, 3883856865622502175),
   (54111, true, 5980392889, 5, 462481711453088),
   (54113, true, 17682882529, 315, 2240393250829292),
   (54131, false, 3459463, 232, 5419086194739),
   (54142, true, 2770658, 7, 1329915840),
   (54165, false, 870435, 67, 226847367000),
   (54166, false, 268851554, 75, 2350569334744),
   (54179, true, 172685881, 8, 2268807645165)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 18 := rfl

end CongruentPoints276

#print axioms CongruentPoints276.on_curve
#print axioms CongruentPoints276.indep
#print axioms CongruentPoints276.count
