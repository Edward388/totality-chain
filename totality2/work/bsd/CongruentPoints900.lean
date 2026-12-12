/-
  bsd/CongruentPoints900.lean — T39 goal G875: points for congruent curves in 178801–179000 with Tunnell A = 2B
  (n = 178815, 178823, 178849, 178894, 178895, 178901, 178935, 178969, 178986, 178990, 178991), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints900
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (178815, true, 249600, 1, 87001200),
   (178823, true, 24879465167, 239, 3578300750315100),
   (178849, false, 214775, 54, 241693996445),
   (178894, true, 30704494, 7, 163057775040),
   (178895, true, 76470914905225, 19941, 245385192204227382400),
   (178901, false, 379525039, 140, 67909440577959),
   (178935, true, 1090975, 1, 1124089300),
   (178969, true, 8617965889, 66, 796751503841735),
   (178986, false, 8000067, 7, 10165606263),
   (178990, true, 2905210, 3, 4120870600),
   (178991, false, 5041, 1, 12703320)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints900

#print axioms CongruentPoints900.on_curve
#print axioms CongruentPoints900.indep
#print axioms CongruentPoints900.count
