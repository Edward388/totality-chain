/-
  bsd/CongruentPoints566.lean — T39 goal G784: points for congruent curves in 112001–112200 with Tunnell A = 2B
  (n = 112001, 112009, 112021, 112027, 112034, 112042, 112066, 112079, 112091, 112110, 112119, 112166, 112182, 112189), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints566
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (112001, true, 17958412081, 391, 725549930412720),
   (112009, true, 129030713941271426089, 20963040, 1354844363373371846890660582187),
   (112021, true, 152971, 1, 40742520),
   (112027, true, 7105725, 7, 12027595140),
   (112034, false, 28922318, 21, 215423587504),
   (112042, false, 434007, 2, 73633035),
   (112066, false, 68774274, 25, 109980634224),
   (112079, false, 23046023, 18, 134722238651),
   (112091, false, 5887, 4, 137605377),
   (112110, true, 1244421, 1, 1382551731),
   (112119, true, 552727, 1, 402385256),
   (112166, true, 25584962209, 382, 3145378503972945),
   (112182, false, 93750, 1, 18864000),
   (112189, false, 29313053, 113, 7754374131504)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints566

#print axioms CongruentPoints566.on_curve
#print axioms CongruentPoints566.indep
#print axioms CongruentPoints566.count
