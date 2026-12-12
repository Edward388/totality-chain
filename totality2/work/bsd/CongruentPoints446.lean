/-
  bsd/CongruentPoints446.lean — T39 goal G677: points for congruent curves in 88001–88200 with Tunnell A = 2B
  (n = 88010, 88015, 88021, 88026, 88035, 88077, 88090, 88095, 88109, 88195), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints446
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (88010, false, 78400, 1, 11197200),
   (88015, true, 13250130160, 219, 1445739971911300),
   (88021, false, 786404, 15, 17548864606),
   (88026, true, 342924, 1, 194086620),
   (88035, true, 5948192973471841, 218622, 324257026491581421227561),
   (88077, true, 2756193, 4, 3932438895),
   (88090, true, 67476940, 19, 488870430300),
   (88095, true, 67704945, 23, 404125167600),
   (88109, true, 13143452, 11, 27868233246),
   (88195, true, 76825225, 22, 559862490525)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints446

#print axioms CongruentPoints446.on_curve
#print axioms CongruentPoints446.indep
#print axioms CongruentPoints446.count
