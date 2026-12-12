/-
  bsd/CongruentPoints654.lean — T39 goal G835: points for congruent curves in 129601–129800 with Tunnell A = 2B
  (n = 129606, 129610, 129626, 129630, 129642, 129694, 129710, 129721, 129727, 129759, 129766, 129774, 129781, 129794), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints654
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (129606, true, 136806, 1, 16199280),
   (129610, false, 129600, 1, 579600),
   (129626, false, 193491527, 54, 4516765598323),
   (129630, true, 3553225, 4, 5438347525),
   (129642, true, 629442, 1, 488675880),
   (129694, false, 20305718, 13, 37183297464),
   (129710, true, 44060940, 13, 253704227700),
   (129721, false, 1540081, 5, 3541823928),
   (129727, true, 140777, 1, 20513220),
   (129759, true, 376768, 1, 217117432),
   (129766, true, 52295698, 9, 370462724632),
   (129774, false, 915359903, 336, 442397741072239),
   (129781, true, 7647327601, 86, 663462415480095),
   (129794, true, 669068766, 17, 17279156409360)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints654

#print axioms CongruentPoints654.on_curve
#print axioms CongruentPoints654.indep
#print axioms CongruentPoints654.count
