/-
  bsd/CongruentPoints609.lean — T39 goal G815: points for congruent curves in 120601–120800 with Tunnell A = 2B
  (n = 120606, 120615, 120649, 120658, 120669, 120694, 120718, 120734, 120742, 120745, 120751, 120765, 120790), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints609
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (120606, false, 11163, 1, 12687939),
   (120615, false, 8663727204, 581, 3702917846697894),
   (120649, true, 217328, 1, 84268932),
   (120658, false, 19404838283, 451, 2093044494694965),
   (120669, false, 11748612, 41, 694107971082),
   (120694, true, 153328, 1, 37028712),
   (120718, false, 9129172, 11, 34452383940),
   (120734, false, 113284532, 31, 266832494292),
   (120742, false, 30863164475, 1043, 22429241346002205),
   (120745, true, 75248284, 11, 640325272698),
   (120751, true, 25573249, 7, 125814923520),
   (120765, true, 50117475, 19, 175010222700),
   (120790, true, 7445740, 7, 12326882700)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints609

#print axioms CongruentPoints609.on_curve
#print axioms CongruentPoints609.indep
#print axioms CongruentPoints609.count
