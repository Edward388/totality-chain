/-
  bsd/CongruentPoints828.lean — T39 goal G859: points for congruent curves in 164401–164600 with Tunnell A = 2B
  (n = 164407, 164410, 164429, 164445, 164455, 164486, 164495, 164498, 164509, 164515, 164577), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints828
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (164407, false, 13352024375, 1777, 59968755560399400),
   (164410, false, 6839290, 7, 11133735600),
   (164429, true, 3761616309288289, 12650, 230701871168855941776087),
   (164445, false, 8967411, 77, 2919559236588),
   (164455, true, 1125721, 2, 969245781),
   (164486, false, 6727, 32, 13814641197),
   (164495, true, 224472226225, 913, 84203808696251400),
   (164498, true, 13424346405625, 4186, 48038606704831917075),
   (164509, false, 150212, 1, 25997862),
   (164515, true, 800865, 2, 408477225),
   (164577, true, 11093729025625, 3014, 36613084517491762475)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints828

#print axioms CongruentPoints828.on_curve
#print axioms CongruentPoints828.indep
#print axioms CongruentPoints828.count
