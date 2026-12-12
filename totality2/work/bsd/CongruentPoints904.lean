/-
  bsd/CongruentPoints904.lean — T39 goal G875: points for congruent curves in 179601–179800 with Tunnell A = 2B
  (n = 179611, 179621, 179645, 179654, 179655, 179691, 179718, 179733, 179741, 179745, 179746, 179751, 179771, 179795), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints904
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (179611, false, 72283, 31, 46406024496),
   (179621, true, 95737993, 14, 871119998307),
   (179645, true, 1809025, 2, 2232948825),
   (179654, false, 51387494, 17, 53169104400),
   (179655, true, 41928055, 11, 232152415300),
   (179691, true, 163882684275, 469, 64385269383333240),
   (179718, true, 6355482, 1, 16015814640),
   (179733, true, 328683, 1, 157767840),
   (179741, true, 9178014198614209, 75050, 873906065429981644406073),
   (179745, false, 23142945, 19, 291627913500),
   (179746, false, 4903983, 8, 23044261401),
   (179751, false, 264407, 2, 343809037),
   (179771, true, 250821, 1, 87598560),
   (179795, false, 73205, 3, 437366600)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints904

#print axioms CongruentPoints904.on_curve
#print axioms CongruentPoints904.indep
#print axioms CongruentPoints904.count
