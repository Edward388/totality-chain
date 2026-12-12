/-
  bsd/CongruentPoints111.lean — T39 goal G170: points for congruent curves in 21001–21200 with Tunnell A = 2B
  (n = 21009, 21014, 21026, 21029, 21030, 21034, 21038, 21041, 21045, 21049, 21063, 21079, 21090, 21115, 21126, 21127, 21170, 21190), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints111
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (21009, true, 34263, 1, 5010012),
   (21014, false, 16667028, 47, 176873796876),
   (21026, false, 10658, 1, 1871136),
   (21029, true, 1530169, 6, 1644931675),
   (21030, true, 2610825798025, 8556, 3407141898538092325),
   (21034, true, 12703626, 17, 39758169360),
   (21038, true, 6605932, 17, 6638961660),
   (21041, true, 59740424431249, 30805, 435191633204466088932),
   (21045, false, 6716405, 49, 129789224200),
   (21049, true, 14292271, 11, 53167248120),
   (21063, true, 37792377, 2, 232329968325),
   (21079, true, 17181663335929, 14282, 68953327142818467195),
   (21090, true, 4942090, 13, 7610818600),
   (21115, true, 25688699035, 897, 3088284684659000),
   (21126, true, 35322, 1, 5320224),
   (21127, true, 977500225, 42, 30539324624185),
   (21170, false, 3069504, 97, 348936866256),
   (21190, true, 19584603025, 524, 2617025617431225)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 18 := rfl

end CongruentPoints111

#print axioms CongruentPoints111.on_curve
#print axioms CongruentPoints111.indep
#print axioms CongruentPoints111.count
