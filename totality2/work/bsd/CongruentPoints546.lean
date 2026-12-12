/-
  bsd/CongruentPoints546.lean — T39 goal G781: points for congruent curves in 108001–108200 with Tunnell A = 2B
  (n = 108006, 108030, 108043, 108049, 108070, 108077, 108114, 108115, 108121, 108129, 108134, 108141, 108165, 108177, 108194, 108199), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints546
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (108006, true, 20683149, 11, 72908100225),
   (108030, false, 3600, 1, 6478200),
   (108043, true, 184093, 1, 63952980),
   (108049, true, 17481335089, 17, 2311325994062400),
   (108070, true, 2805005, 1, 4694376225),
   (108077, true, 52999132, 21, 168741114130),
   (108114, true, 113664, 1, 11828160),
   (108115, true, 264915, 1, 124479600),
   (108121, true, 62823077062201, 23562, 146943601452581418395),
   (108129, true, 212097, 1, 84032136),
   (108134, true, 432666, 1, 275564640),
   (108141, true, 43118592, 19, 120218003136),
   (108165, true, 507840, 1, 353597400),
   (108177, true, 47008369750225, 16604, 249132407089418824985),
   (108194, true, 108288, 1, 1484448),
   (108199, true, 66824835025, 777, 3641900600127140)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 16 := rfl

end CongruentPoints546

#print axioms CongruentPoints546.on_curve
#print axioms CongruentPoints546.indep
#print axioms CongruentPoints546.count
