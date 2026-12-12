/-
  bsd/CongruentPoints56.lean — T39 goal G110: points for congruent curves in 10401–10600 with Tunnell A = 2B
  (n = 10407, 10415, 10421, 10434, 10439, 10445, 10455, 10471, 10489, 10491, 10502, 10505, 10517, 10518, 10534, 10545, 10549, 10553, 10562, 10565, 10581, 10590, 10591), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints56
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (10407, true, 2784189250921, 3570, 4640392937516659219),
   (10415, true, 6934280110905625, 140079, 577182800010568777646500),
   (10421, true, 375769, 6, 13151915),
   (10434, true, 16428, 1, 1626372),
   (10439, true, 5598780625, 667, 233973665012400),
   (10445, false, 3600, 1, 588300),
   (10455, true, 8472282025, 806, 466160939249075),
   (10471, true, 7252491372025, 22069, 13886984220092662140),
   (10489, true, 537289, 7, 114787800),
   (10491, true, 940693, 9, 391328288),
   (10502, false, 3643611139, 1585, 1577302741161609),
   (10505, true, 2006455, 13, 1324260300),
   (10517, true, 65533, 1, 16558620),
   (10518, true, 11532, 1, 507780),
   (10534, true, 124174654, 105, 489733045208),
   (10545, true, 34225, 1, 6023600),
   (10549, true, 54208, 1, 12379752),
   (10553, true, 23723700625, 167, 3653761790097900),
   (10562, false, 3362, 1, 580560),
   (10565, true, 339883330605625, 71162, 6187945383235180102875),
   (10581, true, 546987, 1, 404468064),
   (10590, true, 530160, 7, 79101000),
   (10591, true, 1203409, 7, 1191078720)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 23 := rfl

end CongruentPoints56

#print axioms CongruentPoints56.on_curve
#print axioms CongruentPoints56.indep
#print axioms CongruentPoints56.count
