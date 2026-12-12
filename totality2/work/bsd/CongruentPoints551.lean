/-
  bsd/CongruentPoints551.lean — T39 goal G781: points for congruent curves in 109001–109200 with Tunnell A = 2B
  (n = 109039, 109041, 109047, 109051, 109065, 109069, 109070, 109081, 109095, 109105, 109109, 109114, 109130, 109135, 109181, 109189), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints551
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (109039, true, 3845521, 5, 5319008556),
   (109041, false, 37582608, 229, 35054588000124),
   (109047, true, 1031152, 3, 321249340),
   (109051, true, 86185295371, 555, 23300897852292956),
   (109065, true, 11458140, 1, 38783902950),
   (109069, true, 3797515527280225, 138138, 195741821337045312299095),
   (109070, true, 18301946, 11, 54246967944),
   (109081, true, 35866647721129, 12121, 192165762540724958040),
   (109095, true, 113349705, 26, 916432364925),
   (109105, true, 15693665523958321, 332954, 1252726229993111705696319),
   (109109, true, 252252, 1, 114228114),
   (109114, true, 43169972074, 597, 3894170322891680),
   (109130, true, 7197246, 5, 17867519544),
   (109135, true, 414649708489, 1781, 146979526577086488),
   (109181, true, 400869, 1, 244211940),
   (109189, false, 108900, 1, 2619870)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 16 := rfl

end CongruentPoints551

#print axioms CongruentPoints551.on_curve
#print axioms CongruentPoints551.indep
#print axioms CongruentPoints551.count
