/-
  bsd/CongruentPoints611.lean — T39 goal G815: points for congruent curves in 121001–121200 with Tunnell A = 2B
  (n = 121049, 121055, 121074, 121101, 121110, 121127, 121135, 121191, 121195), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints611
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (121049, true, 7059068, 1, 18752414142),
   (121055, true, 368064, 1, 210875112),
   (121074, false, 45968, 1, 24014744),
   (121101, true, 201243, 1, 72102492),
   (121110, true, 832590, 1, 751627800),
   (121127, false, 87025, 1, 24854340),
   (121135, true, 516264971746225, 29087, 11496836712700424662200),
   (121191, true, 156016, 1, 38808980),
   (121195, true, 28064625625, 478, 764493768007125)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints611

#print axioms CongruentPoints611.on_curve
#print axioms CongruentPoints611.indep
#print axioms CongruentPoints611.count
