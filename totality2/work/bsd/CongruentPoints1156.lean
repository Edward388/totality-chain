/-
  bsd/CongruentPoints1156.lean — T39 goal G901: points for congruent curves in 230001–230200 with Tunnell A = 2B
  (n = 230011, 230046, 230061, 230109, 230111, 230114, 230119, 230126, 230159, 230174), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1156
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (230011, false, 351661627, 47, 6877234152888),
   (230046, true, 59806509, 11, 409362706305),
   (230061, false, 43194212, 21, 603349462178),
   (230109, false, 1957779, 35, 394403764644),
   (230111, true, 215766721, 17, 3015102918960),
   (230114, false, 146882, 1, 67888752),
   (230119, false, 24082079, 60, 4063669611281),
   (230126, true, 49322205942529, 10180, 303204666075319048833),
   (230159, false, 1861247, 12, 45144676927),
   (230174, true, 601754048, 17, 14670963997872)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints1156

#print axioms CongruentPoints1156.on_curve
#print axioms CongruentPoints1156.indep
#print axioms CongruentPoints1156.count
