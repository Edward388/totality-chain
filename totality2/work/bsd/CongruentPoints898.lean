/-
  bsd/CongruentPoints898.lean — T39 goal G875: points for congruent curves in 178401–178600 with Tunnell A = 2B
  (n = 178430, 178445, 178451, 178466, 178467, 178477, 178485, 178486, 178495, 178505, 178514, 178534, 178555, 178562, 178574, 178589, 178590), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints898
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (178430, true, 178605, 1, 3340575),
   (178445, true, 568810881, 32, 12846950030271),
   (178451, true, 653013, 1, 507608772),
   (178466, false, 115600, 1, 46228440),
   (178467, true, 420468252, 13, 8599626924030),
   (178477, true, 198652947025, 258, 88382138977008305),
   (178485, false, 733989815, 1172, 6642017528556475),
   (178486, true, 2158058, 1, 3159396912),
   (178495, true, 9053332201, 182, 652347134098899),
   (178505, true, 335410895, 13, 6117894724800),
   (178514, false, 124722, 1, 45104592),
   (178534, false, 28322, 1, 29665272),
   (178555, true, 16177261555, 167, 1957675452287100),
   (178562, true, 22941702, 11, 36947064840),
   (178574, false, 174262, 1, 16282728),
   (178589, true, 720019900, 51, 14762133789110),
   (178590, false, 13254, 1, 20503656)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 17 := rfl

end CongruentPoints898

#print axioms CongruentPoints898.on_curve
#print axioms CongruentPoints898.indep
#print axioms CongruentPoints898.count
