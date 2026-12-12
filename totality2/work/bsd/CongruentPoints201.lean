/-
  bsd/CongruentPoints201.lean — T39 goal G267: points for congruent curves in 39001–39200 with Tunnell A = 2B
  (n = 39005, 39026, 39045, 39054, 39063, 39065, 39067, 39070, 39109, 39117, 39121, 39130, 39169, 39174, 39185), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints201
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (39005, true, 206045, 1, 91837200),
   (39026, true, 57798, 1, 10249512),
   (39045, false, 314170455, 668, 308766662911125),
   (39054, true, 30096282, 19, 145871974296),
   (39063, false, 370881, 5, 550175472),
   (39065, false, 625, 1, 976500),
   (39067, true, 5577006959368321, 376530, 48720071062930416046631),
   (39070, false, 158420, 3, 124947100),
   (39109, false, 63, 4, 4966689),
   (39117, true, 1456611, 5, 1302882516),
   (39121, true, 230679, 1, 109188060),
   (39130, true, 142814, 1, 51905112),
   (39169, true, 14209308, 19, 5283494358),
   (39174, false, 31974, 1, 4047120),
   (39185, true, 15208834865, 299, 1825181756829900)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 15 := rfl

end CongruentPoints201

#print axioms CongruentPoints201.on_curve
#print axioms CongruentPoints201.indep
#print axioms CongruentPoints201.count
