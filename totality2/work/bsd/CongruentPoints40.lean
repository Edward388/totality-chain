/-
  bsd/CongruentPoints40.lean — T39 goal G94: points for congruent curves in 7201–7400 with Tunnell A = 2B
  (n = 7205, 7210, 7215, 7222, 7223, 7230, 7239, 7285, 7289, 7293, 7295, 7298, 7310, 7311, 7321, 7327, 7334, 7359, 7361, 7366, 7394, 7395, 7397), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints40
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (7205, true, 9591192211225, 6758, 29686100111073177525),
   (7210, true, 5198410, 1, 11852374800),
   (7215, true, 7225, 1, 32300),
   (7222, false, 75988, 823, 1348433897580),
   (7223, true, 37975, 1, 7265160),
   (7230, true, 58081, 2, 12138929),
   (7239, false, 11904393, 53, 56879450244),
   (7285, false, 2846079, 280, 963526585281),
   (7289, false, 132496, 5, 45537492),
   (7293, false, 150212, 21, 1245153610),
   (7295, true, 562875625, 202, 11334105934125),
   (7298, false, 98, 1, 72240),
   (7310, false, 5768966, 773, 10491195395352),
   (7311, false, 1764, 1, 297990),
   (7321, false, 121, 1, 80520),
   (7327, true, 93025, 1, 28284480),
   (7334, false, 157922, 33, 3173256568),
   (7359, true, 9537, 1, 592416),
   (7361, false, 1089, 1, 240240),
   (7366, true, 467741, 7, 203467335),
   (7394, false, 7056, 1, 185640),
   (7395, true, 525625, 8, 165782125),
   (7397, true, 400355478943225, 53878, 7999137067547308034235)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 23 := rfl

end CongruentPoints40

#print axioms CongruentPoints40.on_curve
#print axioms CongruentPoints40.indep
#print axioms CongruentPoints40.count
