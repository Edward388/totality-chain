/-
  bsd/CongruentPoints890.lean — T39 goal G874: points for congruent curves in 176801–177000 with Tunnell A = 2B
  (n = 176847, 176871, 176919, 176930, 176946, 176955, 176979, 176990), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints890
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (176847, true, 4660656361, 5, 318178205949016),
   (176871, true, 46067457, 14, 205917074649),
   (176919, false, 509796, 5, 3136956858),
   (176930, true, 43280770, 7, 278965190400),
   (176946, false, 26411, 3, 258771205),
   (176955, false, 66968055, 316, 144599811723675),
   (176979, true, 987657, 2, 684446301),
   (176990, false, 26411, 1, 28441413)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 8 := rfl

end CongruentPoints890

#print axioms CongruentPoints890.on_curve
#print axioms CongruentPoints890.indep
#print axioms CongruentPoints890.count
