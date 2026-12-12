/-
  bsd/CongruentPoints568.lean — T39 goal G784: points for congruent curves in 112401–112600 with Tunnell A = 2B
  (n = 112405, 112417, 112422, 112470, 112481, 112486, 112489, 112497, 112535, 112549, 112569, 112574, 112591, 112593), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints568
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (112405, true, 14263605, 1, 53867952600),
   (112417, true, 9711117025, 287, 288388480022880),
   (112422, false, 55778, 1, 23052680),
   (112470, true, 1021246, 3, 136833256),
   (112481, true, 2550650884752961, 53937, 127753487184407549829040),
   (112486, true, 251878, 1, 113104992),
   (112489, false, 98192, 1, 17197812),
   (112497, false, 86247, 1, 21212100),
   (112535, true, 4329614338038025, 6837, 284887568895301109322100),
   (112549, false, 4901, 1, 7871760),
   (112569, true, 104827067025, 487, 32820669887775660),
   (112574, true, 142373, 1, 32888163),
   (112591, true, 12287948343889, 5973, 40707893238843645260),
   (112593, true, 76919653048225, 9106, 669627354067765384265)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints568

#print axioms CongruentPoints568.on_curve
#print axioms CongruentPoints568.indep
#print axioms CongruentPoints568.count
