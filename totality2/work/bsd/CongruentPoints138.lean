/-
  bsd/CongruentPoints138.lean — T39 goal G198: points for congruent curves in 26401–26600 with Tunnell A = 2B
  (n = 26414, 26423, 26426, 26441, 26455, 26473, 26474, 26485, 26486, 26489, 26491, 26497, 26510, 26513, 26519, 26535, 26551, 26565, 26574, 26593, 26598), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints138
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (26414, true, 2044242, 7, 2262359184),
   (26423, true, 349129225, 17, 6521918979240),
   (26426, true, 93897523850, 1373, 24389492182673280),
   (26441, true, 20730977, 28, 1029460881),
   (26455, true, 28561, 1, 1819116),
   (26473, true, 30470423, 1, 168196734960),
   (26474, true, 7812126, 5, 21756530376),
   (26485, true, 5556226837225, 9282, 11941527435415858925),
   (26486, false, 195938, 3, 60093496),
   (26489, true, 11706121659241, 15113, 34287493080141744120),
   (26491, false, 491751371, 137, 1629248771640),
   (26497, true, 6958283437897817281, 6143585, 18164376091210879108961727696),
   (26510, false, 7290, 1, 2176200),
   (26513, false, 11025, 1, 2531760),
   (26519, true, 1273691087838481, 110268, 43975766870174803892345),
   (26535, true, 2784145225, 119, 145561292199800),
   (26551, true, 7252249, 7, 19213477800),
   (26565, true, 1309275, 1, 1497810600),
   (26574, true, 14593165248, 173, 1760265996745968),
   (26593, true, 4950967, 9, 9919006300),
   (26598, true, 3572998, 7, 6288476480)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 21 := rfl

end CongruentPoints138

#print axioms CongruentPoints138.on_curve
#print axioms CongruentPoints138.indep
#print axioms CongruentPoints138.count
