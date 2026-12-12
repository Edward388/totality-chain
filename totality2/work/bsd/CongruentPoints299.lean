/-
  bsd/CongruentPoints299.lean — T39 goal G373: points for congruent curves in 58601–58800 with Tunnell A = 2B
  (n = 58611, 58614, 58618, 58630, 58637, 58638, 58645, 58651, 58665, 58674, 58695, 58710, 58729, 58746, 58758, 58765, 58786, 58791), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints299
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (58611, false, 27018003, 31, 256890809736),
   (58614, true, 268072311049, 2010, 65051140172657093),
   (58618, true, 83582, 1, 17225160),
   (58630, false, 19195380, 19, 39067616700),
   (58637, true, 112070396, 35, 910681550694),
   (58638, false, 1376646, 5, 591158808),
   (58645, false, 4356, 1, 3859878),
   (58651, true, 43277458531, 459, 8628332204052280),
   (58665, true, 50197225, 27, 186210662300),
   (58674, true, 63525, 1, 6136515),
   (58695, true, 1221025, 3, 1216428200),
   (58710, true, 22179840, 1, 104456649600),
   (58729, true, 727529, 1, 618522960),
   (58746, true, 63948, 1, 6388668),
   (58758, false, 54150, 1, 5307840),
   (58765, true, 25705715, 17, 97835291400),
   (58786, false, 234650, 251, 1794037975080),
   (58791, true, 1429021803889, 4814, 515296008980528545)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 18 := rfl

end CongruentPoints299

#print axioms CongruentPoints299.on_curve
#print axioms CongruentPoints299.indep
#print axioms CongruentPoints299.count
