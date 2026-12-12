/-
  bsd/CongruentPoints1163.lean — T39 goal G901: points for congruent curves in 231401–231600 with Tunnell A = 2B
  (n = 231415, 231439, 231441, 231449, 231483, 231506, 231519, 231595), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1163
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (231415, true, 2229049, 3, 1185854068),
   (231439, false, 107919487, 41, 3883001265312),
   (231441, false, 39999489, 23, 731834276760),
   (231449, true, 3553225, 2, 6466486845),
   (231483, true, 81559177, 16, 506074693285),
   (231506, false, 555458, 3, 1496654704),
   (231519, true, 17672617, 6, 65512391219),
   (231595, true, 2186275, 3, 975501800)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 8 := rfl

end CongruentPoints1163

#print axioms CongruentPoints1163.on_curve
#print axioms CongruentPoints1163.indep
#print axioms CongruentPoints1163.count
