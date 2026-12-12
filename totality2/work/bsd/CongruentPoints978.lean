/-
  bsd/CongruentPoints978.lean — T39 goal G883: points for congruent curves in 194401–194600 with Tunnell A = 2B
  (n = 194421, 194439, 194446, 194465, 194469, 194485, 194502, 194545, 194558, 194565, 194577, 194578, 194590), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints978
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (194421, true, 240267, 1, 69196896),
   (194439, true, 271663, 1, 98885332),
   (194446, true, 538118, 1, 368072712),
   (194465, true, 198025, 1, 16634100),
   (194469, false, 938742948, 329, 644292699462126),
   (194485, false, 1764, 1, 8168034),
   (194502, false, 43923, 1, 39710385),
   (194545, true, 1540081, 1, 1895930304),
   (194558, true, 3159942404623225, 522, 177630995745064726133165),
   (194565, false, 28224, 1, 32341176),
   (194577, false, 2474991, 5, 6588174348),
   (194578, true, 57440000, 17, 88773232800),
   (194590, true, 133730226190, 579, 42690817866664000)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints978

#print axioms CongruentPoints978.on_curve
#print axioms CongruentPoints978.indep
#print axioms CongruentPoints978.count
