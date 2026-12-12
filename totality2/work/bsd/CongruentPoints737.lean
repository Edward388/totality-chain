/-
  bsd/CongruentPoints737.lean — T39 goal G845: points for congruent curves in 146201–146400 with Tunnell A = 2B
  (n = 146206, 146258, 146285, 146302, 146305, 146310, 146335, 146341), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints737
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (146206, true, 51070189688281, 6200, 362748303769507926429),
   (146258, true, 1666350, 1, 2142742560),
   (146285, true, 5607763225, 126, 382231780345675),
   (146302, true, 1424293, 3, 648053315),
   (146305, false, 17661145, 11, 5107056600),
   (146310, true, 500082337225, 1848, 14464329789240325),
   (146335, true, 2157961, 3, 2511202616),
   (146341, false, 137917, 1, 18172908)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 8 := rfl

end CongruentPoints737

#print axioms CongruentPoints737.on_curve
#print axioms CongruentPoints737.indep
#print axioms CongruentPoints737.count
