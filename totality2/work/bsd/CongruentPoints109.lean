/-
  bsd/CongruentPoints109.lean — T39 goal G168: points for congruent curves in 20601–20800 with Tunnell A = 2B
  (n = 20609, 20615, 20643, 20651, 20654, 20670, 20679, 20702, 20735, 20742, 20761, 20774), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints109
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (20609, true, 1892091681, 254, 58555522909065),
   (20615, false, 52111, 4, 74349687),
   (20643, true, 24843, 1, 2178540),
   (20651, false, 5038523, 41, 77096924856),
   (20654, true, 33784654, 7, 196283714880),
   (20670, true, 365170, 3, 189888400),
   (20679, true, 35115638964025, 23218, 197326224341004644965),
   (20702, true, 19480582, 29, 38571552360),
   (20735, true, 21025, 1, 504600),
   (20742, false, 4414107, 61, 161890103475),
   (20761, true, 1603822149241, 8520, 694857760318143539),
   (20774, true, 83521, 2, 2431935)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints109

#print axioms CongruentPoints109.on_curve
#print axioms CongruentPoints109.indep
#print axioms CongruentPoints109.count
