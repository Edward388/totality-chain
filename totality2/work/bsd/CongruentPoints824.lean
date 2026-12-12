/-
  bsd/CongruentPoints824.lean — T39 goal G858: points for congruent curves in 163601–163800 with Tunnell A = 2B
  (n = 163614, 163618, 163631, 163639, 163699, 163729, 163735, 163785), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints824
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (163614, false, 52090154, 33, 1229773411880),
   (163618, true, 294185164, 15, 5006148935788),
   (163631, true, 275630250025, 537, 142571007728889740),
   (163639, true, 22822146226009, 1241, 109020518911121586600),
   (163699, false, 170519443, 287, 176060544868104),
   (163729, true, 37878489309312961, 64903, 7370839791843918208748160),
   (163735, true, 883436447569, 607, 828415073373503772),
   (163785, false, 23755649375, 693, 11557271269657000)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 8 := rfl

end CongruentPoints824

#print axioms CongruentPoints824.on_curve
#print axioms CongruentPoints824.indep
#print axioms CongruentPoints824.count
