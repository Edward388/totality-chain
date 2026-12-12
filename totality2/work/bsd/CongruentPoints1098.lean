/-
  bsd/CongruentPoints1098.lean — T39 goal G895: points for congruent curves in 218401–218600 with Tunnell A = 2B
  (n = 218406, 218454, 218478, 218485, 218501, 218519, 218535, 218541, 218545, 218554, 218569, 218595), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1098
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (218406, true, 4099262214, 41, 261402470981280),
   (218454, true, 272322, 1, 84849336),
   (218478, true, 1560000, 1, 1929236400),
   (218485, true, 13795615920025, 2394, 51028784692601070475),
   (218501, false, 23430692, 13, 138152848482),
   (218519, true, 3791872, 3, 6313039264),
   (218535, true, 11016735, 7, 8593053300),
   (218541, true, 164124291, 5, 2101447421964),
   (218545, false, 276248900, 87, 27107374297150),
   (218554, false, 164738, 1, 58293144),
   (218569, true, 31982236, 9, 150629062870),
   (218595, true, 678795, 1, 529460100)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints1098

#print axioms CongruentPoints1098.on_curve
#print axioms CongruentPoints1098.indep
#print axioms CongruentPoints1098.count
