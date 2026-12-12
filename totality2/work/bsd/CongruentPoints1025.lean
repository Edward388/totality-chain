/-
  bsd/CongruentPoints1025.lean — T39 goal G887: points for congruent curves in 203801–204000 with Tunnell A = 2B
  (n = 203818, 203819, 203835, 203849, 203854, 203881, 203919, 203923, 203962, 203963), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1025
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (203818, true, 2571651618147178009, 169680, 4123984941521676615936238973),
   (203819, false, 1445213, 3, 1358120456),
   (203835, true, 5177409, 2, 11633638023),
   (203849, false, 177625343, 156, 66074164682239),
   (203854, true, 468846, 1, 289096080),
   (203881, true, 8924391961, 16, 843063965738115),
   (203919, false, 81225, 1, 53307540),
   (203923, false, 117833960367, 836, 27520249955569575),
   (203962, false, 220280103, 34, 1247855004285),
   (203963, false, 2005056, 5, 6638656872)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints1025

#print axioms CongruentPoints1025.on_curve
#print axioms CongruentPoints1025.indep
#print axioms CongruentPoints1025.count
