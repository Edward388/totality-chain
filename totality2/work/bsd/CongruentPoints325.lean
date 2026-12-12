/-
  bsd/CongruentPoints325.lean — T39 goal G407: points for congruent curves in 63801–64000 with Tunnell A = 2B
  (n = 63826, 63858, 63865, 63895, 63910, 63911, 63915, 63921, 63974), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints325
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (63826, false, 6112350, 13, 21973011360),
   (63858, false, 2585976686, 385, 463024821114512),
   (63865, true, 714025, 3, 357958900),
   (63895, true, 49239280436920716025, 1511769, 345513989870186296008883974200),
   (63910, true, 26522650, 17, 98027714400),
   (63911, true, 5342167783969, 339, 12347410177521055000),
   (63915, false, 212415, 2, 65571975),
   (63921, true, 75504, 1, 11042460),
   (63974, true, 2115898, 1, 3076404912)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints325

#print axioms CongruentPoints325.on_curve
#print axioms CongruentPoints325.indep
#print axioms CongruentPoints325.count
