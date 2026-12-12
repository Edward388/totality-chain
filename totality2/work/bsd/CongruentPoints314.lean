/-
  bsd/CongruentPoints314.lean — T39 goal G389: points for congruent curves in 61601–61800 with Tunnell A = 2B
  (n = 61639, 61655, 61661, 61670, 61690, 61693, 61711, 61745, 61754, 61755, 61761, 61766, 61770, 61790), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints314
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (61639, true, 376161098686129, 9705, 7294727771613643153492),
   (61655, false, 13483844, 15, 11971476946),
   (61661, true, 750005787166275025, 3174478, 363731295518327602727723535),
   (61670, false, 7220, 1, 5204100),
   (61690, true, 607600, 3, 192392200),
   (61693, true, 5519900, 1, 12967901070),
   (61711, true, 26962831831, 561, 3071046965884820),
   (61745, true, 347657640625, 2353, 37286477895315000),
   (61754, false, 1517824, 5, 347771424),
   (61755, true, 130491, 1, 41525136),
   (61761, false, 44100, 1, 9080190),
   (61766, true, 21432802, 3, 99191007656),
   (61770, true, 92016, 1, 20688264),
   (61790, true, 2687255311225, 6578, 442580795445521325)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints314

#print axioms CongruentPoints314.on_curve
#print axioms CongruentPoints314.indep
#print axioms CongruentPoints314.count
