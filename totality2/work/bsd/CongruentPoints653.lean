/-
  bsd/CongruentPoints653.lean — T39 goal G835: points for congruent curves in 129401–129600 with Tunnell A = 2B
  (n = 129415, 129426, 129479, 129489, 129490, 129495, 129506, 129541, 129543, 129549, 129585, 129595), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints653
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (129415, true, 100674847849, 870, 7375933194271507),
   (129426, true, 542124, 1, 387618660),
   (129479, true, 288877225729, 1455, 49006238629754692),
   (129489, false, 37553, 1, 24014744),
   (129490, true, 145805740, 1, 1760604310500),
   (129495, true, 547686601317025, 35351, 12245049853771573985300),
   (129506, true, 1211913, 2, 1206134853),
   (129541, false, 3157316, 5, 1280589498),
   (129543, true, 6210279248355625, 202851, 251107176347909572969700),
   (129549, false, 12338199, 26, 304546144365),
   (129585, true, 168540, 1, 44241750),
   (129595, true, 129605, 1, 579600)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints653

#print axioms CongruentPoints653.on_curve
#print axioms CongruentPoints653.indep
#print axioms CongruentPoints653.count
