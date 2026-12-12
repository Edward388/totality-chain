/-
  bsd/CongruentPoints400.lean — T39 goal G609: points for congruent curves in 78801–79000 with Tunnell A = 2B
  (n = 78806, 78819, 78826, 78846, 78851, 78859, 78870, 78873, 78881, 78931, 78937, 78949, 78990, 78995), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints400
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (78806, false, 37908, 1, 13451724),
   (78819, true, 94987, 1, 16337764),
   (78826, true, 110902, 1, 25979184),
   (78846, false, 11175222, 37, 358898027832),
   (78851, false, 52615915519, 1760, 54710789561039871),
   (78859, true, 1234475, 1, 1368785880),
   (78870, true, 411906, 1, 259469496),
   (78873, true, 7096546081, 90, 595392657166729),
   (78881, true, 7270400, 7, 16603844160),
   (78931, true, 367108353, 4, 7033780796673),
   (78937, false, 14808697, 991, 298322727911160),
   (78949, true, 579819671508025, 7038, 13961418335118282772315),
   (78990, true, 277440, 1, 140086800),
   (78995, true, 93499, 1, 15294468)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints400

#print axioms CongruentPoints400.on_curve
#print axioms CongruentPoints400.indep
#print axioms CongruentPoints400.count
