/-
  bsd/CongruentPoints642.lean — T39 goal G831: points for congruent curves in 127201–127400 with Tunnell A = 2B
  (n = 127218, 127237, 127238, 127239, 127259, 127265, 127281, 127335, 127361, 127374, 127379, 127381, 127398), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints642
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (127218, true, 612157, 1, 468497575),
   (127237, true, 34803009373, 423, 4910848359624460),
   (127238, true, 633938, 1, 494471640),
   (127239, true, 24641953, 1, 122322654692),
   (127259, true, 145475, 1, 26883780),
   (127265, true, 2018552590173025, 125253, 13346783704040373404900),
   (127281, true, 1151329, 3, 123845660),
   (127335, true, 1626105625, 37, 65194831616500),
   (127361, true, 123067533329, 781, 33484647645840300),
   (127374, false, 1127, 2, 17104157),
   (127379, true, 27275164, 3, 142320380930),
   (127381, true, 146812, 1, 27967686),
   (127398, true, 127500, 1, 1820700)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints642

#print axioms CongruentPoints642.on_curve
#print axioms CongruentPoints642.indep
#print axioms CongruentPoints642.count
