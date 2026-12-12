/-
  bsd/CongruentPoints521.lean — T39 goal G772: points for congruent curves in 103001–103200 with Tunnell A = 2B
  (n = 103033, 103065, 103070, 103071, 103089, 103105, 103111, 103118, 103147, 103153, 103159, 103170, 103191, 103193), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints521
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (103033, true, 105625, 1, 7558200),
   (103065, false, 55815, 2, 96500475),
   (103070, true, 254320, 1, 117249000),
   (103071, true, 122247, 1, 22982436),
   (103089, true, 106251712, 31, 395860634344),
   (103105, false, 1375929, 5, 2556755256),
   (103111, true, 272473, 1, 131650728),
   (103118, true, 8694630025, 106, 803500117772805),
   (103147, true, 26257275, 7, 132031027920),
   (103153, true, 26711541959041, 3315, 137929453703268757964),
   (103159, true, 159607, 1, 48655824),
   (103170, false, 7220, 7, 429553900),
   (103191, true, 107484, 1, 9859590),
   (103193, false, 2082249, 5, 2197787124)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints521

#print axioms CongruentPoints521.on_curve
#print axioms CongruentPoints521.indep
#print axioms CongruentPoints521.count
