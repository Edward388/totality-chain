/-
  bsd/CongruentPoints891.lean — T39 goal G874: points for congruent curves in 177001–177200 with Tunnell A = 2B
  (n = 177002, 177015, 177038, 177041, 177042, 177045, 177078, 177099, 177119, 177123, 177143, 177159, 177177, 177190, 177198), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints891
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (177002, true, 329525, 1, 159556005),
   (177015, true, 37073577025, 201, 7004259338005900),
   (177038, false, 2322576, 5, 5741794968),
   (177041, true, 460059601, 31, 9168248071920),
   (177042, true, 137473113, 8, 1606373325405),
   (177045, true, 23487600, 11, 46673180100),
   (177078, true, 21728454, 5, 99160123392),
   (177099, true, 183027, 1, 19766916),
   (177119, true, 437019025, 29, 8588811473340),
   (177123, true, 728433, 2, 144472545),
   (177143, true, 350147943289, 1140, 156115064059166413),
   (177159, false, 2916, 1, 9565290),
   (177177, true, 252252, 1, 90180090),
   (177190, true, 397150, 1, 223992600),
   (177198, false, 922082, 3, 1249468640)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 15 := rfl

end CongruentPoints891

#print axioms CongruentPoints891.on_curve
#print axioms CongruentPoints891.indep
#print axioms CongruentPoints891.count
