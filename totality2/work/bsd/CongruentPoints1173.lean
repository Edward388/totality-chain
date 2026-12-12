/-
  bsd/CongruentPoints1173.lean — T39 goal G902: points for congruent curves in 233401–233600 with Tunnell A = 2B
  (n = 233426, 233430, 233449, 233495, 233521, 233590, 233597), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1173
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (233426, false, 450302503, 122, 73104200581629),
   (233430, true, 11718186, 7, 8718330384),
   (233449, false, 633383327, 72, 25952751730927),
   (233495, true, 4490521237225, 282, 9515714842701284525),
   (233521, true, 4192951009, 86, 247402987296855),
   (233590, true, 33900489, 10, 143046651237),
   (233597, false, 98397, 1, 66457560)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 7 := rfl

end CongruentPoints1173

#print axioms CongruentPoints1173.on_curve
#print axioms CongruentPoints1173.indep
#print axioms CongruentPoints1173.count
