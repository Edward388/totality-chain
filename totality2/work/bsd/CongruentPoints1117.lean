/-
  bsd/CongruentPoints1117.lean — T39 goal G897: points for congruent curves in 222201–222400 with Tunnell A = 2B
  (n = 222205, 222207, 222222, 222243, 222261, 222285, 222343, 222361, 222365, 222370, 222385), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1117
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (222205, true, 14162190025, 242, 664980278588925),
   (222207, true, 489631869169, 1335, 201477180174507928),
   (222222, true, 350350, 1, 160320160),
   (222243, true, 41263117, 13, 109759891220),
   (222261, true, 516152731, 23, 11418176967560),
   (222285, true, 264915, 1, 74176200),
   (222343, true, 40201975, 7, 245362052760),
   (222361, true, 2077901511840025, 90168, 46694945952173853349885),
   (222365, true, 208097564, 5, 3000858201762),
   (222370, false, 1039330, 7, 11057686800),
   (222385, true, 25040551, 9, 87040955276)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints1117

#print axioms CongruentPoints1117.on_curve
#print axioms CongruentPoints1117.indep
#print axioms CongruentPoints1117.count
