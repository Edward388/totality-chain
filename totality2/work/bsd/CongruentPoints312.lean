/-
  bsd/CongruentPoints312.lean — T39 goal G387: points for congruent curves in 61201–61400 with Tunnell A = 2B
  (n = 61210, 61215, 61230, 61238, 61241, 61243, 61271, 61295, 61334, 61386), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints312
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (61210, false, 57600, 1, 4970400),
   (61215, true, 168540, 1, 64466550),
   (61230, false, 230400, 17, 8493105600),
   (61238, true, 1528153354225, 3306, 1698249190706022185),
   (61241, false, 27218687, 1176, 441865893160063),
   (61243, false, 1192464, 5, 1048672716),
   (61271, true, 34031763529, 193, 6263943933524040),
   (61295, true, 108149557321, 1239, 17532986778673444),
   (61334, true, 1589966, 1, 2003357160),
   (61386, true, 62400, 1, 2798640)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints312

#print axioms CongruentPoints312.on_curve
#print axioms CongruentPoints312.indep
#print axioms CongruentPoints312.count
