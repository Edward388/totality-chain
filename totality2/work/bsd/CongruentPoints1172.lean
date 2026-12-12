/-
  bsd/CongruentPoints1172.lean — T39 goal G902: points for congruent curves in 233201–233400 with Tunnell A = 2B
  (n = 233247, 233279, 233285, 233306, 233310, 233345, 233359, 233373, 233378), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1172
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (233247, true, 720447, 1, 578574360),
   (233279, true, 160833883681, 719, 42676694534305440),
   (233285, true, 48721338965, 263, 10147288150248600),
   (233306, true, 312542, 1, 116265624),
   (233310, true, 3927385, 2, 7560216125),
   (233345, true, 60269680, 11, 413374667700),
   (233359, true, 451690009, 26, 8995282624245),
   (233373, true, 216951319900, 551, 95510901229968770),
   (233378, true, 632770791549401569, 1630530, 98784559489822814018103247)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints1172

#print axioms CongruentPoints1172.on_curve
#print axioms CongruentPoints1172.indep
#print axioms CongruentPoints1172.count
