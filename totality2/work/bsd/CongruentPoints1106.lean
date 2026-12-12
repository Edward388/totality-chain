/-
  bsd/CongruentPoints1106.lean — T39 goal G896: points for congruent curves in 220001–220200 with Tunnell A = 2B
  (n = 220018, 220022, 220049, 220066, 220082, 220087, 220094, 220097, 220101, 220110), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1106
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (220018, true, 13663150, 7, 31026230880),
   (220022, true, 44981073, 4, 300753423705),
   (220049, true, 18423447289, 194, 2233770118923525),
   (220066, true, 12333706, 3, 42753070360),
   (220082, true, 2858506225, 106, 76664288946135),
   (220087, false, 18611600, 43, 1753753168020),
   (220094, true, 863298, 1, 775617408),
   (220097, true, 12567025, 7, 22869844320),
   (220101, true, 897148, 1, 823789862),
   (220110, true, 889350, 1, 812611800)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints1106

#print axioms CongruentPoints1106.on_curve
#print axioms CongruentPoints1106.indep
#print axioms CongruentPoints1106.count
