/-
  bsd/CongruentPoints194.lean — T39 goal G259: points for congruent curves in 37601–37800 with Tunnell A = 2B
  (n = 37646, 37653, 37679, 37685, 37686, 37694, 37695, 37705, 37706, 37733, 37734, 37758, 37762, 37765, 37770, 37774, 37797), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints194
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (37646, true, 54208, 1, 9081072),
   (37653, true, 583737, 2, 430890075),
   (37679, true, 14701320001, 409, 1610382289787040),
   (37685, true, 6000172725625, 6794, 14066391664519978875),
   (37686, true, 7172902, 13, 8837015264),
   (37694, true, 62658, 1, 12528768),
   (37695, true, 13532505, 4, 49731955875),
   (37705, true, 346553755611067225, 2968788, 57866870042071064605677475),
   (37706, true, 47721656250, 1093, 3442038437556000),
   (37733, true, 8788875001, 70, 823765900663749),
   (37734, false, 37538, 1, 744184),
   (37758, true, 68208, 1, 14835240),
   (37762, false, 120159, 20, 5235755889),
   (37765, true, 1526074225, 148, 50098256669175),
   (37770, true, 37845, 1, 463275),
   (37774, true, 286081389, 31, 4799651036895),
   (37797, false, 588627, 79, 180979861140)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 17 := rfl

end CongruentPoints194

#print axioms CongruentPoints194.on_curve
#print axioms CongruentPoints194.indep
#print axioms CongruentPoints194.count
