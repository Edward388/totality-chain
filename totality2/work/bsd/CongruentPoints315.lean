/-
  bsd/CongruentPoints315.lean — T39 goal G390: points for congruent curves in 61801–62000 with Tunnell A = 2B
  (n = 61815, 61829, 61845, 61855, 61899, 61919, 61926, 61935, 61937, 61945, 61953, 61977, 61978), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints315
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (61815, true, 255025, 1, 124947100),
   (61829, true, 80897450478601, 21138, 683874186050321719075),
   (61845, true, 1613230080, 1, 64795443451200),
   (61855, true, 255025, 2, 31216575),
   (61899, true, 578163, 1, 437091228),
   (61919, true, 252252, 1, 122816694),
   (61926, true, 96774, 1, 23134320),
   (61935, true, 62660415300390625, 770093, 12707871190681156265912500),
   (61937, true, 15917809, 15, 30689535752),
   (61945, true, 68424508945, 522, 17345414124241775),
   (61953, true, 101980151817, 1069, 23440036948299720),
   (61977, true, 374229025, 12, 7237401522895),
   (61978, true, 1357225, 2, 1554565515)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints315

#print axioms CongruentPoints315.on_curve
#print axioms CongruentPoints315.indep
#print axioms CongruentPoints315.count
