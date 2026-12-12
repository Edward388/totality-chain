/-
  bsd/CongruentPoints261.lean — T39 goal G333: points for congruent curves in 51001–51200 with Tunnell A = 2B
  (n = 51017, 51023, 51045, 51051, 51054, 51127, 51163, 51179, 51186, 51198), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints261
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (51017, false, 419033, 7, 1595314680),
   (51023, true, 8872338447, 269, 759916851815100),
   (51045, false, 17405, 1, 6330700),
   (51051, true, 77077, 1, 16032016),
   (51054, true, 727218, 1, 618620112),
   (51127, true, 13983149754025, 16309, 12173114632711225020),
   (51163, true, 73134007489, 510, 19447674699192263),
   (51179, true, 58621, 1, 6921060),
   (51186, true, 11491257, 14, 18995047821),
   (51198, true, 59248, 1, 7257880)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints261

#print axioms CongruentPoints261.on_curve
#print axioms CongruentPoints261.indep
#print axioms CongruentPoints261.count
