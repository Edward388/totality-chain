/-
  bsd/CongruentPoints462.lean — T39 goal G704: points for congruent curves in 91201–91400 with Tunnell A = 2B
  (n = 91205, 91210, 91214, 91239, 91245, 91247, 91254, 91267, 91298, 91337, 91358, 91361, 91390), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints462
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (91205, true, 289298703005, 523, 155024002585077600),
   (91210, true, 152460, 1, 47701500),
   (91214, true, 70508422, 17, 549119590536),
   (91239, true, 13522201225, 378, 417609885041245),
   (91245, true, 24260384841, 346, 3374023289817411),
   (91247, true, 17780938395025, 9414, 66774971478869537455),
   (91254, true, 400428, 1, 246720852),
   (91267, false, 2238016, 5, 664542648),
   (91298, true, 69692400, 17, 538497945720),
   (91337, true, 19159643471929, 7990, 79886921619516205467),
   (91358, true, 2306400625, 134, 77861132090775),
   (91361, false, 2307332767, 364, 570797908792593),
   (91390, false, 3389481459, 355, 640841640076911)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints462

#print axioms CongruentPoints462.on_curve
#print axioms CongruentPoints462.indep
#print axioms CongruentPoints462.count
