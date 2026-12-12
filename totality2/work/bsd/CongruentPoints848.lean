/-
  bsd/CongruentPoints848.lean — T39 goal G870: points for congruent curves in 168401–168600 with Tunnell A = 2B
  (n = 168454, 168461, 168465, 168495, 168510, 168539, 168566, 168586, 168589, 168590), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints848
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (168454, true, 1267838, 1, 1414907208),
   (168461, true, 1624114386847726225, 3005554, 723129075706023250436927505),
   (168465, true, 1042441, 2, 812061539),
   (168495, true, 174231, 1, 18507204),
   (168510, false, 206099210, 97, 22568712309800),
   (168539, true, 793611940801, 1378, 646953204854973255),
   (168566, false, 26935138, 13, 48141746856),
   (168586, true, 206998, 1, 54647472),
   (168589, true, 161553852, 11, 2036975967306),
   (168590, true, 190165788204000625, 552544, 79832101111662165021023625)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints848

#print axioms CongruentPoints848.on_curve
#print axioms CongruentPoints848.indep
#print axioms CongruentPoints848.count
