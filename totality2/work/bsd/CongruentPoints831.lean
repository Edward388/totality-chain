/-
  bsd/CongruentPoints831.lean — T39 goal G859: points for congruent curves in 165001–165200 with Tunnell A = 2B
  (n = 165030, 165055, 165110, 165126, 165163, 165178, 165189, 165191, 165198), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints831
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (165030, true, 636237546025, 1428, 430689971351084075),
   (165055, true, 167373857695, 17, 68474902320052800),
   (165110, false, 654199, 2, 73263099),
   (165126, false, 1930850, 7, 10918268360),
   (165163, false, 1332634027, 127, 84203990293200),
   (165178, true, 59067063729534700225, 8617868, 444062180313947254387570510815),
   (165189, true, 1962597, 1, 2739699144),
   (165191, true, 5798061025, 29, 441366604487160),
   (165198, false, 1350723, 7, 9275813415)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints831

#print axioms CongruentPoints831.on_curve
#print axioms CongruentPoints831.indep
#print axioms CongruentPoints831.count
