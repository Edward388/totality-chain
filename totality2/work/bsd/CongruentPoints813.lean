/-
  bsd/CongruentPoints813.lean — T39 goal G857: points for congruent curves in 161401–161600 with Tunnell A = 2B
  (n = 161445, 161446, 161466, 161479, 161510, 161582), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints813
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (161445, false, 262205, 21, 36456983200),
   (161446, true, 312890625, 44, 254575989375),
   (161466, true, 171462, 1, 23887584),
   (161479, false, 993271, 7, 7823424120),
   (161510, true, 299290, 1, 137846400),
   (161582, true, 75458794, 15, 574392339928)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 6 := rfl

end CongruentPoints813

#print axioms CongruentPoints813.on_curve
#print axioms CongruentPoints813.indep
#print axioms CongruentPoints813.count
