/-
  bsd/CongruentPoints86.lean — T39 goal G140: points for congruent curves in 16001–16200 with Tunnell A = 2B
  (n = 16005, 16014, 16031, 16034, 16037, 16057, 16069, 16079, 16086, 16089, 16095, 16107, 16135, 16147, 16151, 16153, 16154, 16159, 16162, 16165, 16166, 16185, 16195, 16198), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints86
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (16005, true, 23672979, 19, 111697344792),
   (16014, true, 125709900, 83, 675740996460),
   (16031, true, 877969, 7, 367453920),
   (16034, false, 1922, 1, 697872),
   (16037, false, 9583, 4, 25100985),
   (16057, false, 1092025, 17, 4713108840),
   (16069, true, 1090948915225, 5922, 975680310223582795),
   (16079, false, 11025, 1, 1228920),
   (16086, true, 40362, 1, 7437024),
   (16089, true, 748225, 1, 647064980),
   (16095, true, 373404, 1, 227963142),
   (16107, true, 24843, 1, 2981160),
   (16135, true, 106682146977025, 63133, 879168865136797941600),
   (16147, true, 33112003, 7, 190482096120),
   (16151, true, 271441, 3, 119434040),
   (16153, true, 64547404153, 843, 16137620182405540),
   (16154, true, 1116225, 8, 444616095),
   (16159, true, 367137, 4, 157939761),
   (16162, true, 54936162, 49, 288222296160),
   (16165, false, 15876, 1, 383418),
   (16166, true, 110737100, 17, 1164267721980),
   (16185, true, 21025, 1, 1945900),
   (16195, true, 133225, 2, 42491475),
   (16198, true, 8745100, 1, 25861066140)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 24 := rfl

end CongruentPoints86

#print axioms CongruentPoints86.on_curve
#print axioms CongruentPoints86.indep
#print axioms CongruentPoints86.count
