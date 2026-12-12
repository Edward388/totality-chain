/-
  bsd/CongruentPoints379.lean — T39 goal G567: points for congruent curves in 74601–74800 with Tunnell A = 2B
  (n = 74613, 74661, 74679, 74685, 74703, 74734, 74766), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints379
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (74613, true, 2227731, 5, 1817828496),
   (74661, true, 45319227, 19, 245267656524),
   (74679, true, 8488513, 9, 17350520572),
   (74685, true, 91533936, 31, 543505628484),
   (74703, false, 44100, 1, 12662370),
   (74734, true, 4830534, 7, 6923765400),
   (74766, false, 1225275, 13, 13920538995)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 7 := rfl

end CongruentPoints379

#print axioms CongruentPoints379.on_curve
#print axioms CongruentPoints379.indep
#print axioms CongruentPoints379.count
