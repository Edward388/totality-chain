/-
  bsd/CongruentPoints581.lean — T39 goal G786: points for congruent curves in 115001–115200 with Tunnell A = 2B
  (n = 115005, 115010, 115031, 115035, 115039, 115042, 115063, 115090, 115102, 115109, 115115, 115134, 115141, 115158, 115185, 115194, 115195), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints581
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (115005, true, 123420, 1, 15736050),
   (115010, true, 1082410, 3, 329329000),
   (115031, false, 12544, 1, 12806640),
   (115035, false, 398535, 2, 145196325),
   (115039, true, 59967990076, 655, 8341451653515426),
   (115042, false, 819650, 7, 5049245760),
   (115063, false, 2259009, 5, 2676674664),
   (115090, true, 124855705993225, 10074, 1389005404885326758075),
   (115102, false, 96148, 1, 19620900),
   (115109, false, 31700051, 17, 56798014980),
   (115115, false, 87765860, 29, 382804544850),
   (115134, true, 157106329968, 811, 54560472281701848),
   (115141, true, 35530671699121, 11316, 192694222765144069865),
   (115158, false, 17608176411, 1825, 50841563558656563),
   (115185, true, 18051135, 11, 48738064500),
   (115194, true, 237606, 1, 101298960),
   (115195, true, 1166445, 1, 1253626500)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 17 := rfl

end CongruentPoints581

#print axioms CongruentPoints581.on_curve
#print axioms CongruentPoints581.indep
#print axioms CongruentPoints581.count
