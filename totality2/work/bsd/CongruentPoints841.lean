/-
  bsd/CongruentPoints841.lean — T39 goal G869: points for congruent curves in 167001–167200 with Tunnell A = 2B
  (n = 167006, 167014, 167034, 167065, 167070, 167074, 167078, 167097, 167127, 167165, 167169, 167171, 167178, 167181, 167185, 167195), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints841
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (167006, true, 3602558, 1, 6830449968),
   (167014, false, 2491650, 23, 139405302120),
   (167034, true, 169362, 1, 11516616),
   (167065, true, 8072583498868249, 217701, 141335922924473154594668),
   (167070, false, 1579220, 67, 942471948700),
   (167074, false, 4624, 1, 11356680),
   (167078, false, 74683171, 65, 6066149122983),
   (167097, true, 85386567, 19, 558428148180),
   (167127, true, 89795498703, 281, 26615863581524100),
   (167165, true, 21273840, 11, 30401752500),
   (167169, false, 3437316, 5, 4407211998),
   (167171, false, 959065775, 84, 21266139459545),
   (167178, true, 907137, 2, 583807455),
   (167181, false, 24510151239, 566, 7455231775484955),
   (167185, false, 164836, 1, 11338362),
   (167195, true, 2754081, 4, 1086582321)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 16 := rfl

end CongruentPoints841

#print axioms CongruentPoints841.on_curve
#print axioms CongruentPoints841.indep
#print axioms CongruentPoints841.count
