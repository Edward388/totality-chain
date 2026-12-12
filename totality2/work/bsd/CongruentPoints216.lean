/-
  bsd/CongruentPoints216.lean — T39 goal G283: points for congruent curves in 42001–42200 with Tunnell A = 2B
  (n = 42001, 42005, 42014, 42029, 42035, 42070, 42073, 42074, 42090, 42109, 42126, 42130, 42154, 42159, 42161, 42166, 42177, 42191, 42195), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints216
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (42001, true, 1853390753550625, 53784, 79618744713056429882575),
   (42005, true, 394805, 1, 246661800),
   (42014, true, 3532482, 7, 5395229664),
   (42029, false, 2598544, 17, 19126645980),
   (42035, true, 22216716515, 407, 3144618230367600),
   (42070, false, 33620, 1, 4637100),
   (42073, false, 7225, 1, 3523080),
   (42074, true, 2693114666, 35, 139734202429536),
   (42090, true, 78579454, 35, 525648810392),
   (42109, false, 1052676, 5, 10421082),
   (42126, true, 104076, 1, 30702420),
   (42130, true, 733445, 1, 627095475),
   (42154, false, 37307522, 163, 6837087255432),
   (42159, false, 4037903, 16, 20112390089),
   (42161, true, 6028288, 9, 12196909088),
   (42166, true, 15327341, 1, 60006540015),
   (42177, true, 437520071209, 275, 289391273084296448),
   (42191, true, 10001344, 15, 9955721672),
   (42195, true, 1364305, 4, 1384769575)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 19 := rfl

end CongruentPoints216

#print axioms CongruentPoints216.on_curve
#print axioms CongruentPoints216.indep
#print axioms CongruentPoints216.count
