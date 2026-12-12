/-
  bsd/CongruentPoints556.lean — T39 goal G782: points for congruent curves in 110001–110200 with Tunnell A = 2B
  (n = 110010, 110031, 110047, 110055, 110057, 110078, 110093, 110126, 110130, 110166), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints556
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (110010, false, 19548150, 29, 399819340800),
   (110031, false, 1147041, 5, 2677727052),
   (110047, false, 3109375, 31, 186401907000),
   (110055, true, 9281305, 6, 25569995275),
   (110057, false, 2598544, 5, 1457865396),
   (110078, false, 93150, 1, 17901360),
   (110093, true, 1306103836801, 2420, 1298130791381924799),
   (110126, true, 5190642, 1, 11823167664),
   (110130, false, 14059375679, 1364, 24237766143537569),
   (110166, true, 90441162, 1, 860099862384)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints556

#print axioms CongruentPoints556.on_curve
#print axioms CongruentPoints556.indep
#print axioms CongruentPoints556.count
