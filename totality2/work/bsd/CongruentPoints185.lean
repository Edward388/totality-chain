/-
  bsd/CongruentPoints185.lean — T39 goal G249: points for congruent curves in 35801–36000 with Tunnell A = 2B
  (n = 35805, 35814, 35815, 35826, 35841, 35855, 35926, 35931, 35953, 35970, 35985, 35990), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints185
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (35805, true, 10359580, 13, 27064402750),
   (35814, true, 397150, 1, 249263560),
   (35815, true, 422168565025, 2867, 196607627422559400),
   (35826, false, 23696414, 395, 27210086648416),
   (35841, false, 47104239, 89, 1921446628920),
   (35855, true, 21093102095, 511, 2745137158951200),
   (35926, true, 58667158, 7, 449155761648),
   (35931, true, 38332, 1, 2614346),
   (35953, false, 1311025, 13, 6793207140),
   (35970, false, 41504034, 41, 283280890464),
   (35985, true, 712860, 1, 601107750),
   (35990, false, 114490900, 451, 78319028640300)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints185

#print axioms CongruentPoints185.on_curve
#print axioms CongruentPoints185.indep
#print axioms CongruentPoints185.count
