/-
  bsd/CongruentPoints1182.lean — T39 goal G903: points for congruent curves in 235201–235400 with Tunnell A = 2B
  (n = 235229, 235235, 235255, 235274, 235290, 235293, 235329, 235365), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1182
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (235229, false, 66308, 37, 82923431514),
   (235235, true, 84196035, 17, 455781202800),
   (235255, true, 1443348373530625, 17138, 54771990282907817633625),
   (235274, false, 221231114, 31, 694027108320),
   (235290, true, 17442150, 1, 72838418400),
   (235293, false, 157036508975, 926, 50197477753397105),
   (235329, true, 179992129383472849, 733410, 54288658800376222366830257),
   (235365, true, 257091, 1, 52446564)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 8 := rfl

end CongruentPoints1182

#print axioms CongruentPoints1182.on_curve
#print axioms CongruentPoints1182.indep
#print axioms CongruentPoints1182.count
