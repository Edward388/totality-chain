/-
  bsd/CongruentPoints451.lean — T39 goal G688: points for congruent curves in 89001–89200 with Tunnell A = 2B
  (n = 89029, 89039, 89059, 89094, 89105, 89110, 89117, 89121, 89155, 89159, 89162, 89166, 89185, 89191, 89194), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints451
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (89029, true, 5725860063764569, 100058, 427990753417060747605525),
   (89039, true, 29234085831, 89, 4996982801286300),
   (89059, true, 242984243, 43, 2785192471068),
   (89094, false, 3500148, 353, 20770217818524),
   (89105, true, 192058680025, 878, 78601501386434325),
   (89110, true, 126350, 1, 31840200),
   (89117, true, 195083, 1, 76648740),
   (89121, true, 43401927, 1, 285931895076),
   (89155, true, 240669375595, 1599, 37872761244917500),
   (89159, false, 7785503, 96, 2292616943441),
   (89162, false, 132971498, 73, 5260114099680),
   (89166, true, 99372, 1, 13827996),
   (89185, true, 524362358232858721, 2146725, 235795567727448727298256356),
   (89191, true, 478970573929, 1463, 304017515897759280),
   (89194, false, 60543, 4, 350829759)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 15 := rfl

end CongruentPoints451

#print axioms CongruentPoints451.on_curve
#print axioms CongruentPoints451.indep
#print axioms CongruentPoints451.count
