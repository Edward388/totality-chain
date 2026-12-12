/-
  bsd/CongruentPoints455.lean — T39 goal G692: points for congruent curves in 89801–90000 with Tunnell A = 2B
  (n = 89809, 89835, 89870, 89895, 89902, 89911, 89934, 89941, 89954), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints455
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (89809, true, 36039605281, 503, 5310602414140800),
   (89835, true, 674160, 1, 548597700),
   (89870, true, 6621120, 1, 17035590000),
   (89895, true, 97500, 1, 11787750),
   (89902, true, 149374060942, 1239, 22086529769458720),
   (89911, true, 4481689, 7, 1740428040),
   (89934, true, 103693902, 23, 938222425296),
   (89941, true, 15283557, 7, 57211846824),
   (89954, false, 63504, 1, 16054920)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints455

#print axioms CongruentPoints455.on_curve
#print axioms CongruentPoints455.indep
#print axioms CongruentPoints455.count
