/-
  bsd/CongruentPoints122.lean — T39 goal G181: points for congruent curves in 23201–23400 with Tunnell A = 2B
  (n = 23205, 23206, 23218, 23233, 23254, 23258, 23259, 23270, 23294, 23329, 23341, 23359, 23374, 23381, 23385), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints122
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (23205, true, 31875, 1, 3901500),
   (23206, true, 160178, 1, 63430488),
   (23218, true, 70356650, 23, 581081602920),
   (23233, false, 10130463, 92, 625055419695),
   (23254, true, 292336, 3, 110356840),
   (23258, true, 3830842, 7, 7158457440),
   (23259, true, 79707, 1, 21523824),
   (23270, true, 4165330, 9, 7580900600),
   (23294, false, 356611, 5, 274931463),
   (23329, false, 1089329, 7, 361683960),
   (23341, true, 32047193, 2, 181419159573),
   (23359, true, 124609, 1, 43207200),
   (23374, true, 473327043703856329, 915064, 325364659237732607808760965),
   (23381, true, 390052348, 129, 542698111718),
   (23385, true, 4406460, 11, 7090782750)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 15 := rfl

end CongruentPoints122

#print axioms CongruentPoints122.on_curve
#print axioms CongruentPoints122.indep
#print axioms CongruentPoints122.count
