/-
  bsd/CongruentPoints878.lean — T39 goal G873: points for congruent curves in 174401–174600 with Tunnell A = 2B
  (n = 174405, 174426, 174455, 174458, 174477, 174505, 174517, 174521, 174529, 174531, 174549, 174566, 174585, 174590), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints878
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (174405, true, 178605, 1, 16272900),
   (174426, false, 117978, 1, 44128224),
   (174455, false, 64009, 1, 41058864),
   (174458, true, 208658, 1, 52287240),
   (174477, true, 183027, 1, 23652720),
   (174505, false, 354025, 13, 17546085900),
   (174517, true, 840244833, 32, 23798921645295),
   (174521, true, 105434473160641, 4689, 1081897573771100703500),
   (174529, true, 6061712449, 34, 471685263095865),
   (174531, false, 219303, 2, 310380651),
   (174549, true, 215883, 1, 59024952),
   (174566, true, 613312, 1, 460443984),
   (174585, false, 381924, 13, 18232478874),
   (174590, true, 34481525, 11, 160028757525)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints878

#print axioms CongruentPoints878.on_curve
#print axioms CongruentPoints878.indep
#print axioms CongruentPoints878.count
