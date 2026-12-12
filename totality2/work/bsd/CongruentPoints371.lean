/-
  bsd/CongruentPoints371.lean — T39 goal G542: points for congruent curves in 73001–73200 with Tunnell A = 2B
  (n = 73015, 73047, 73055, 73079, 73086, 73110, 73122, 73138, 73146, 73151, 73158, 73195), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints371
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (73015, true, 7769541025, 138, 673789305121975),
   (73047, false, 219024, 5, 848480724),
   (73055, false, 70756, 1, 4836678),
   (73079, true, 3006219241, 161, 127988486109000),
   (73086, false, 15123, 1, 8793279),
   (73110, false, 65610, 1, 8262000),
   (73122, true, 99372, 1, 21212100),
   (73138, true, 3553225, 2, 6675088485),
   (73146, true, 920748, 1, 880717068),
   (73151, true, 714025, 1, 600176460),
   (73158, false, 51842, 1, 11753000),
   (73195, true, 75645, 1, 5252100)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints371

#print axioms CongruentPoints371.on_curve
#print axioms CongruentPoints371.indep
#print axioms CongruentPoints371.count
