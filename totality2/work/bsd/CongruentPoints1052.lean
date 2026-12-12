/-
  bsd/CongruentPoints1052.lean — T39 goal G890: points for congruent curves in 209201–209400 with Tunnell A = 2B
  (n = 209218, 209274, 209293, 209306, 209334, 209338, 209345, 209355, 209361, 209365), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1052
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (209218, true, 117927193, 18, 1047909294685),
   (209274, false, 209503434062, 1561, 212800528748930408),
   (209293, true, 5574212394529, 4990, 4670308833335290167),
   (209306, true, 261440344559689, 20712, 3970132076787425400005),
   (209334, true, 231852, 1, 47993364),
   (209338, true, 94188094, 15, 791595132328),
   (209345, false, 202500, 1, 23892750),
   (209355, true, 215475, 1, 23669100),
   (209361, true, 5276703403728241, 89688, 363258722628080637974135),
   (209365, true, 38604783361, 374, 4942229299311591)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints1052

#print axioms CongruentPoints1052.on_curve
#print axioms CongruentPoints1052.indep
#print axioms CongruentPoints1052.count
