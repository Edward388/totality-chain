/-
  bsd/CongruentPoints1162.lean — T39 goal G901: points for congruent curves in 231201–231400 with Tunnell A = 2B
  (n = 231270, 231281, 231287, 231306, 231319, 231334, 231353, 231374, 231382, 231385), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1162
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (231270, true, 613470, 1, 445044600),
   (231281, true, 58861440908385361, 434560, 9573584072400593635515609),
   (231287, true, 28375263, 1, 151145567580),
   (231306, true, 437473062, 37, 6313348205424),
   (231319, true, 27459723564999049, 220002, 4154938903547239635724195),
   (231334, false, 701860294, 79, 33425090799120),
   (231353, true, 235225, 1, 20614440),
   (231374, false, 4965012, 17, 148583993532),
   (231382, true, 5747500, 1, 13767854100),
   (231385, false, 53361, 1, 52009188)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints1162

#print axioms CongruentPoints1162.on_curve
#print axioms CongruentPoints1162.indep
#print axioms CongruentPoints1162.count
