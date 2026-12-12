/-
  bsd/CongruentPoints862.lean — T39 goal G871: points for congruent curves in 171201–171400 with Tunnell A = 2B
  (n = 171210, 171213, 171241, 171245, 171249, 171269, 171290, 171319, 171327, 171329, 171339, 171390, 171391, 171395), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints862
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (171210, true, 204490, 1, 50564800),
   (171213, true, 261237, 1, 100847340),
   (171241, true, 1042441, 1, 1049873880),
   (171245, true, 6973805, 1, 18410845200),
   (171249, true, 19933734237013129, 268286, 2211827298144909609500765),
   (171269, true, 3313408, 3, 5338935728),
   (171290, false, 151290, 1, 31242000),
   (171319, false, 112225, 1, 43363740),
   (171327, true, 8955648, 7, 9333464400),
   (171329, true, 1593579014997649, 32841, 63186008717106042049520),
   (171339, true, 80501163, 17, 569472988608),
   (171390, true, 970225, 2, 676246825),
   (171391, true, 2239134796333009, 48470, 104227493592694253030223),
   (171395, false, 109409895, 26, 398811643125)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints862

#print axioms CongruentPoints862.on_curve
#print axioms CongruentPoints862.indep
#print axioms CongruentPoints862.count
