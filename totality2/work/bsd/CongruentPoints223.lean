/-
  bsd/CongruentPoints223.lean — T39 goal G292: points for congruent curves in 43401–43600 with Tunnell A = 2B
  (n = 43401, 43405, 43435, 43441, 43446, 43486, 43491, 43494, 43501, 43507, 43519, 43530, 43549, 43554, 43555, 43582, 43595), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints223
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (43401, true, 395641, 3, 39564100),
   (43405, true, 178605, 1, 73218600),
   (43435, true, 186515, 1, 78336300),
   (43441, true, 16995408939006481, 579697, 1134517051114437739345200),
   (43446, true, 1153776, 5, 418055976),
   (43486, true, 881314, 1, 826355040),
   (43491, true, 53067, 1, 7004844),
   (43494, false, 722402, 17, 10665918152),
   (43501, true, 9537425793465025, 442962, 415560877559471291636665),
   (43507, true, 128417963587225, 6816, 1455073283513801469635),
   (43519, true, 12338393886025, 1757, 43337334853007930160),
   (43530, false, 126150, 11, 1870221600),
   (43549, true, 1874161, 6, 1405874015),
   (43554, false, 18910122, 223, 9418210329528),
   (43555, false, 23951871, 28, 119111292033),
   (43582, true, 62508677, 19, 478298566515),
   (43595, true, 206045, 1, 91410900)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 17 := rfl

end CongruentPoints223

#print axioms CongruentPoints223.on_curve
#print axioms CongruentPoints223.indep
#print axioms CongruentPoints223.count
