/-
  bsd/CongruentPoints886.lean — T39 goal G874: points for congruent curves in 176001–176200 with Tunnell A = 2B
  (n = 176015, 176041, 176046, 176054, 176099, 176111, 176115, 176142, 176154, 176170, 176174, 176190, 176191), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints886
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (176015, false, 388736201, 181, 113434516616568),
   (176041, true, 1015277597823241, 71640, 14756868041768967312539),
   (176046, true, 826062, 1, 733543056),
   (176054, false, 1580642, 3, 138676888),
   (176099, true, 216832, 1, 58910544),
   (176111, false, 3794931712, 199, 360456958200768),
   (176115, true, 21028131, 5, 94290139404),
   (176142, false, 1922, 3, 69499520),
   (176154, true, 907137, 2, 544152609),
   (176170, true, 10689017580, 193, 872344758919500),
   (176174, false, 1048450292, 297, 502039585001492),
   (176190, true, 176610, 1, 5115600),
   (176191, true, 604569635016459121, 86663, 470076408058930522597596240)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints886

#print axioms CongruentPoints886.on_curve
#print axioms CongruentPoints886.indep
#print axioms CongruentPoints886.count
