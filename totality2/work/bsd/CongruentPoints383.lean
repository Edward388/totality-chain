/-
  bsd/CongruentPoints383.lean — T39 goal G579: points for congruent curves in 75401–75600 with Tunnell A = 2B
  (n = 75405, 75415, 75418, 75426, 75445, 75454, 75459, 75477, 75486, 75505, 75523, 75545, 75551, 75570, 75578, 75579), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints383
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (75405, true, 45946780, 17, 274187409650),
   (75415, true, 867031011025, 2271, 721539391524172100),
   (75418, false, 19969047, 86, 2490990648405),
   (75426, false, 41128314422, 1597, 38110209891718328),
   (75445, true, 4768124, 5, 9562472682),
   (75454, true, 1481089, 4, 1044167745),
   (75459, false, 61347, 1, 10882872),
   (75477, true, 16734237533096161, 76270, 2164010487496864745332841),
   (75486, false, 4678223, 8, 2607907049),
   (75505, true, 211420638025, 902, 93018105482252925),
   (75523, true, 4911737525158344169, 1247130, 10882495591173804961837145197),
   (75545, true, 39358945, 17, 205453692900),
   (75551, true, 10885063, 1, 35911699572),
   (75570, true, 214245, 1, 92792925),
   (75578, true, 1105150, 1, 1159081320),
   (75579, true, 10404709, 5, 33003736948)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 16 := rfl

end CongruentPoints383

#print axioms CongruentPoints383.on_curve
#print axioms CongruentPoints383.indep
#print axioms CongruentPoints383.count
