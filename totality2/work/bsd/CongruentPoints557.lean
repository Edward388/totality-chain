/-
  bsd/CongruentPoints557.lean — T39 goal G782: points for congruent curves in 110201–110400 with Tunnell A = 2B
  (n = 110209, 110262, 110271, 110289, 110290, 110310, 110319, 110334, 110346, 110377, 110390), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints557
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (110209, true, 1357225, 3, 1079265320),
   (110262, true, 5734846, 5, 12042990856),
   (110271, true, 892257, 1, 836358984),
   (110289, true, 300125857, 36, 4571907609871),
   (110290, true, 994077841, 62, 28348991649561),
   (110310, true, 70332962713140625, 695826, 12136308627843358953225625),
   (110319, false, 1400388, 19, 47099147634),
   (110334, true, 2646525, 1, 4301661735),
   (110346, true, 722454, 1, 606861360),
   (110377, false, 13176369551, 360, 639241183529207),
   (110390, true, 1308910, 1, 1492157400)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints557

#print axioms CongruentPoints557.on_curve
#print axioms CongruentPoints557.indep
#print axioms CongruentPoints557.count
