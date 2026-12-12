/-
  bsd/CongruentPoints768.lean — T39 goal G848: points for congruent curves in 152401–152600 with Tunnell A = 2B
  (n = 152401, 152418, 152430, 152445, 152481, 152546), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints768
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (152401, true, 208849, 1, 65259600),
   (152418, false, 1834602, 17, 59611222440),
   (152430, false, 33620, 1, 27260900),
   (152445, false, 114005, 1, 34171300),
   (152481, true, 153328, 1, 6301988),
   (152546, false, 25538, 1, 24033744)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 6 := rfl

end CongruentPoints768

#print axioms CongruentPoints768.on_curve
#print axioms CongruentPoints768.indep
#print axioms CongruentPoints768.count
