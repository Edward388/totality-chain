/-
  bsd/CongruentPoints964.lean — T39 goal G881: points for congruent curves in 191601–191800 with Tunnell A = 2B
  (n = 191631, 191665, 191697, 191701, 191719, 191723, 191730, 191735, 191739, 191761, 191770, 191771, 191795), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints964
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (191631, true, 61847313, 17, 216517820112),
   (191665, true, 28429210929025, 10323, 105438825131480001100),
   (191697, true, 135583645857, 787, 24105782359907820),
   (191701, true, 4283231742409, 754, 8861693519640367875),
   (191719, true, 319836622681, 1007, 143628777229750920),
   (191723, true, 247284667, 23, 3546510551640),
   (191730, true, 247500, 1, 77863500),
   (191735, false, 753424, 5, 4108932324),
   (191739, true, 50592120964331216449, 6090996, 356277427227822544917132505375),
   (191761, true, 13444960227169, 8265, 11107819220087053072),
   (191770, true, 725805, 1, 596369775),
   (191771, true, 983053, 1, 955961748),
   (191795, true, 2093045, 1, 3015343500)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints964

#print axioms CongruentPoints964.on_curve
#print axioms CongruentPoints964.indep
#print axioms CongruentPoints964.count
