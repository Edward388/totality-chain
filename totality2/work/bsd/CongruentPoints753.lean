/-
  bsd/CongruentPoints753.lean — T39 goal G846: points for congruent curves in 149401–149600 with Tunnell A = 2B
  (n = 149406, 149421, 149430, 149437, 149489, 149495, 149506, 149511, 149545, 149574), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints753
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (149406, false, 124394, 1, 29187080),
   (149421, false, 363, 1, 2846844),
   (149430, true, 350263920, 23, 6386186921400),
   (149437, true, 1468125, 1, 1769632200),
   (149489, true, 2503803245985334225, 372232, 3961735128849662651347550745),
   (149495, true, 331052545, 9, 6019420411900),
   (149506, true, 289100, 1, 133043820),
   (149511, true, 3396900412, 41, 197438690386034),
   (149545, true, 4593655, 1, 9840276600),
   (149574, false, 578, 1, 3595976)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints753

#print axioms CongruentPoints753.on_curve
#print axioms CongruentPoints753.indep
#print axioms CongruentPoints753.count
