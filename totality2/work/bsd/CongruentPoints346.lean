/-
  bsd/CongruentPoints346.lean — T39 goal G465: points for congruent curves in 68001–68200 with Tunnell A = 2B
  (n = 68005, 68011, 68029, 68034, 68057, 68066, 68070, 68106, 68126, 68151), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints346
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (68005, true, 398687427889, 230, 251727771266236287),
   (68011, false, 130390703, 48, 992347015591),
   (68029, true, 1435815258975409, 121110, 39121001600843603680577),
   (68034, true, 107916, 1, 27518580),
   (68057, false, 11425364775, 1393, 14063020742460360),
   (68066, true, 36543430588816321, 715662, 2094942133901435768299135),
   (68070, true, 310005, 1, 168392475),
   (68106, true, 515094, 1, 366437520),
   (68126, false, 1430416, 5, 1105656552),
   (68151, true, 99665321282026201, 1206482, 3035205863563317378859925)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints346

#print axioms CongruentPoints346.on_curve
#print axioms CongruentPoints346.indep
#print axioms CongruentPoints346.count
