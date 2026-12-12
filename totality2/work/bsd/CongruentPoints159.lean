/-
  bsd/CongruentPoints159.lean — T39 goal G221: points for congruent curves in 30601–30800 with Tunnell A = 2B
  (n = 30601, 30615, 30617, 30621, 30646, 30678, 30679, 30695, 30702, 30705, 30721, 30739, 30745, 30751, 30765, 30797, 30799), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints159
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (30601, true, 1124255175481, 791, 1191885000274789080),
   (30615, true, 555025, 1, 412864100),
   (30617, true, 11969669397841, 7515, 40977352635630501736),
   (30621, true, 5419917, 13, 3750582564),
   (30646, true, 786366, 5, 157100664),
   (30678, true, 99372, 1, 29795220),
   (30679, true, 82312379228689, 43329, 533507967345988154060),
   (30695, true, 7150131604729, 10507, 16835737988642768292),
   (30702, true, 41081082, 29, 204798124440),
   (30705, true, 423729, 2, 263983167),
   (30721, true, 32951791, 23, 164550569280),
   (30739, true, 2309661339049, 8140, 1655188606755444843),
   (30745, true, 406780, 3, 190169650),
   (30751, true, 5873441, 4, 14184360015),
   (30765, true, 2146225, 8, 1251249175),
   (30797, true, 165997, 1, 66457560),
   (30799, true, 9777452161, 210, 957430395373159)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 17 := rfl

end CongruentPoints159

#print axioms CongruentPoints159.on_curve
#print axioms CongruentPoints159.indep
#print axioms CongruentPoints159.count
