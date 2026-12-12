/-
  bsd/CongruentPoints98.lean — T39 goal G156: points for congruent curves in 18401–18600 with Tunnell A = 2B
  (n = 18403, 18410, 18445, 18447, 18465, 18479, 18497, 18506, 18507, 18510, 18519, 18530, 18546, 18561, 18582, 18595, 18599), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints98
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (18403, true, 22275, 1, 1873080),
   (18410, true, 33892810, 39, 111168416800),
   (18445, true, 411692400, 149, 861432039300),
   (18447, true, 2637921, 10, 3062626281),
   (18465, false, 51282015, 79, 739036794600),
   (18479, true, 18513, 1, 152592),
   (18497, true, 3045025, 11, 3602873580),
   (18506, true, 27702, 1, 3430944),
   (18507, true, 3682893, 7, 6850180980),
   (18510, true, 983040, 7, 375897600),
   (18519, true, 170778922834081, 5335, 2231769491477778186604),
   (18530, true, 297025, 4, 9801825),
   (18546, true, 19602, 1, 888624),
   (18561, true, 72361, 1, 18813860),
   (18582, false, 2884802, 83, 217368365480),
   (18595, true, 19845, 1, 976500),
   (18599, true, 12270832, 3, 42980414876)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 17 := rfl

end CongruentPoints98

#print axioms CongruentPoints98.on_curve
#print axioms CongruentPoints98.indep
#print axioms CongruentPoints98.count
