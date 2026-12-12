/-
  bsd/CongruentPoints1127.lean — T39 goal G898: points for congruent curves in 224201–224400 with Tunnell A = 2B
  (n = 224214, 224257, 224281, 224294, 224315, 224367, 224378, 224390), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1127
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (224214, true, 2067414, 1, 2955098880),
   (224257, true, 2350832, 1, 3587957340),
   (224281, false, 172668473, 161, 76358804654616),
   (224294, true, 4156506, 1, 8461734240),
   (224315, false, 176400, 1, 58197300),
   (224367, false, 7688100, 503, 157399902494730),
   (224378, false, 336875, 27, 94938260725),
   (224390, false, 376133310, 43, 3396101507400)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 8 := rfl

end CongruentPoints1127

#print axioms CongruentPoints1127.on_curve
#print axioms CongruentPoints1127.indep
#print axioms CongruentPoints1127.count
