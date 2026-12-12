/-
  bsd/CongruentPoints659.lean — T39 goal G836: points for congruent curves in 130601–130800 with Tunnell A = 2B
  (n = 130606, 130645, 130659, 130690, 130710, 130711, 130730, 130754, 130755, 130767, 130799), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints659
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (130606, true, 150822, 1, 29292984),
   (130645, false, 12996, 1, 14819658),
   (130659, true, 2286848041, 132, 10340333634475),
   (130690, false, 617694035, 87, 19202505601825),
   (130710, false, 123210, 1, 15318000),
   (130711, false, 74263, 1, 29312976),
   (130730, false, 106904330, 31, 682305764400),
   (130754, true, 945452, 1, 910470276),
   (130755, true, 214245, 1, 78556500),
   (130767, false, 7110831, 10, 29264333553),
   (130799, true, 252353257479, 1111, 97430504155854900)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints659

#print axioms CongruentPoints659.on_curve
#print axioms CongruentPoints659.indep
#print axioms CongruentPoints659.count
