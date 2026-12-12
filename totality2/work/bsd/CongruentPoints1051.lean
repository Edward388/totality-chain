/-
  bsd/CongruentPoints1051.lean — T39 goal G890: points for congruent curves in 209001–209200 with Tunnell A = 2B
  (n = 209001, 209005, 209009, 209023, 209045, 209047, 209055, 209062, 209065, 209066, 209090, 209094, 209099, 209113, 209118, 209155, 209165, 209182, 209185, 209190, 209195), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1051
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (209001, true, 44951292, 1, 301375937214),
   (209005, false, 2371600, 29, 270666095700),
   (209009, true, 4315023, 1, 8952917952),
   (209023, true, 1536950871721225, 84337, 15277957374073382568060),
   (209045, false, 11719805, 9, 41838708700),
   (209047, true, 51631200625, 477, 4563900739534400),
   (209055, false, 261855, 2, 406387575),
   (209062, false, 45927, 2, 178942365),
   (209065, true, 4839289225, 117, 271466673055300),
   (209066, true, 22275253, 9, 68299107877),
   (209090, false, 10115, 9, 1703339225),
   (209094, true, 212268, 1, 16848972),
   (209099, true, 33803099, 7, 187287294480),
   (209113, false, 96775, 1, 57666840),
   (209118, true, 46300467850, 467, 1718650869677560),
   (209155, false, 55696, 1, 47578308),
   (209165, true, 376475, 1, 192063300),
   (209182, true, 71622920637418921, 53120, 19167403771619178681162219),
   (209185, true, 17906236, 9, 24504683966),
   (209190, false, 138902717840, 897, 35428455534014200),
   (209195, true, 26111719900, 89, 4210919896061550)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 21 := rfl

end CongruentPoints1051

#print axioms CongruentPoints1051.on_curve
#print axioms CongruentPoints1051.indep
#print axioms CongruentPoints1051.count
