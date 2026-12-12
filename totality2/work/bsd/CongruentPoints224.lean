/-
  bsd/CongruentPoints224.lean — T39 goal G293: points for congruent curves in 43601–43800 with Tunnell A = 2B
  (n = 43617, 43622, 43631, 43646, 43649, 43654, 43670, 43673, 43709, 43719, 43734, 43737, 43745, 43746, 43766, 43769, 43791, 43795), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints224
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (43617, true, 125692, 1, 41792590),
   (43622, true, 3292178, 7, 4543205640),
   (43631, true, 996096721, 97, 28643735973840),
   (43646, true, 3033397, 3, 5238676619),
   (43649, true, 14777432896876225, 390488, 1603864628710759164914655),
   (43654, false, 5016047, 12, 8485680007),
   (43670, false, 11, 1, 144837),
   (43673, false, 392768, 3, 9444520),
   (43709, true, 3963583849, 280, 125395700264757),
   (43719, true, 2172144, 7, 529460100),
   (43734, false, 85061742, 173, 12046462590888),
   (43737, true, 66063, 1, 12725820),
   (43745, false, 13689, 1, 4861116),
   (43746, true, 406836282, 1, 8205962208984),
   (43766, false, 4070791, 10, 3242842323),
   (43769, true, 688367, 1, 569967876),
   (43791, true, 58110657, 2, 442977538311),
   (43795, true, 212521, 2, 55467981)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 18 := rfl

end CongruentPoints224

#print axioms CongruentPoints224.on_curve
#print axioms CongruentPoints224.indep
#print axioms CongruentPoints224.count
