/-
  bsd/CongruentPoints21.lean — T39 goal G73: points for congruent curves in 3601–3800 with Tunnell A = 2B
  (n = 3601, 3603, 3606, 3615, 3621, 3634, 3638, 3655, 3674, 3679, 3685, 3687, 3705, 3710, 3711, 3713, 3746, 3759, 3761, 3765, 3766, 3774, 3778, 3783, 3790, 3791, 3794), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints21
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (3601, true, 1338649, 18, 759344885),
   (3603, true, 1442401, 20, 70677649),
   (3606, true, 4332, 1, 158004),
   (3615, true, 1452025, 7, 1736621900),
   (3621, true, 37792377, 38, 230096187909),
   (3634, true, 5202, 1, 268464),
   (3638, false, 1058, 3, 1064440),
   (3655, true, 180625, 7, 9970500),
   (3674, true, 23276, 1, 3506580),
   (3679, false, 2883204, 157, 153903026850),
   (3685, true, 485621360, 149, 10548597404100),
   (3687, false, 35721, 5, 16059708),
   (3705, true, 105625, 1, 34307000),
   (3710, true, 2905210, 9, 4925274200),
   (3711, true, 5717459636641, 39038, 2008244194937020745),
   (3713, true, 4225, 1, 131040),
   (3746, false, 853776, 137, 64960424760),
   (3759, false, 86247, 79, 6889624812),
   (3761, true, 152271675905281, 168777, 1335261751275572984240),
   (3765, true, 3840, 1, 46800),
   (3766, true, 532350, 11, 200807880),
   (3774, true, 8063746, 15, 22771091456),
   (3778, true, 7136642, 17, 18840734880),
   (3783, false, 324900, 61, 8021492010),
   (3790, false, 285610, 11, 191747400),
   (3791, true, 728433, 8, 586205577),
   (3794, true, 38642, 1, 7559376)]

theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
theorem count : pts.length = 27 := rfl

end CongruentPoints21

#print axioms CongruentPoints21.on_curve
#print axioms CongruentPoints21.indep
#print axioms CongruentPoints21.count
