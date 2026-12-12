/-
  bsd/CongruentPoints1007.lean — T39 goal G886: points for congruent curves in 200201–200400 with Tunnell A = 2B
  (n = 200226, 200245, 200270, 200294, 200298, 200305, 200310, 200343, 200353, 200362), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1007
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (200226, true, 132749838, 19, 1282894434432),
   (200245, false, 1518005, 3, 1196827100),
   (200270, true, 32905195053025, 438, 188754106241944709425),
   (200294, false, 10186864475, 1069, 23078791774002285),
   (200298, true, 3591057, 4, 3070353735),
   (200305, true, 278138095, 31, 3348278520600),
   (200310, true, 364764510, 29, 6179110799400),
   (200343, false, 762047, 2, 216452665),
   (200353, true, 74669824, 15, 514380354832),
   (200362, true, 1667138, 1, 2136967800)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints1007

#print axioms CongruentPoints1007.on_curve
#print axioms CongruentPoints1007.indep
#print axioms CongruentPoints1007.count
