/-
  bsd/CongruentPoints893.lean — T39 goal G874: points for congruent curves in 177401–177600 with Tunnell A = 2B
  (n = 177422, 177430, 177474, 177515, 177530, 177537, 177562, 177567, 177590, 177593), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints893
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (177422, true, 90804161, 20, 539791320159),
   (177430, true, 2759680, 3, 3738996800),
   (177474, true, 1885026, 1, 2576574000),
   (177515, true, 3331592320225, 3656, 4268811694482159825),
   (177530, true, 798006001, 62, 11685299162199),
   (177537, true, 1597839417, 22, 63777984475365),
   (177562, true, 247500, 1, 85776900),
   (177567, true, 714025, 2, 61812595),
   (177590, true, 1218350, 1, 1330438200),
   (177593, true, 63295743537, 122, 15910459681342785)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints893

#print axioms CongruentPoints893.on_curve
#print axioms CongruentPoints893.indep
#print axioms CongruentPoints893.count
