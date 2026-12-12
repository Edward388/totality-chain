/-
  bsd/CongruentPoints414.lean — T39 goal G629: points for congruent curves in 81601–81800 with Tunnell A = 2B
  (n = 81601, 81606, 81655, 81669, 81679, 81686, 81687, 81690, 81713, 81726, 81739, 81751, 81779), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints414
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (81601, true, 595408801, 85, 2030146704924),
   (81606, true, 2464014, 5, 2168912088),
   (81655, false, 3980025, 37, 222871065900),
   (81669, false, 1550883, 7, 4594125276),
   (81679, true, 216119401, 30, 2987730552851),
   (81686, true, 30449918, 19, 41886047112),
   (81687, true, 297690382047, 1163, 150821593180280640),
   (81690, false, 23362115, 29, 312274414025),
   (81713, true, 83025, 1, 4236120),
   (81726, true, 1345776, 1, 1558320840),
   (81739, true, 61728162262437841, 205134, 15312628983732770524392305),
   (81751, true, 9703081710529, 7490, 26635549585191427833),
   (81779, true, 8102693, 7, 20046518388)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints414

#print axioms CongruentPoints414.on_curve
#print axioms CongruentPoints414.indep
#print axioms CongruentPoints414.count
