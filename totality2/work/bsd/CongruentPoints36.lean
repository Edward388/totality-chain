/-
  bsd/CongruentPoints36.lean — T39 goal G90: points for congruent curves in 6401–6600 with Tunnell A = 2B
  (n = 6402, 6405, 6409, 6411, 6415, 6441, 6454, 6461, 6485, 6486, 6494, 6495, 6501, 6510, 6511, 6519, 6529, 6531, 6541, 6545, 6555, 6565, 6567, 6574, 6589, 6594), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints36
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (6402, true, 235225, 4, 102699235),
   (6405, true, 19845, 1, 2646000),
   (6409, true, 243049, 6, 37672595),
   (6411, false, 507, 7, 7073352),
   (6415, true, 11931532182025, 38649, 24556346551655370100),
   (6441, true, 319225, 7, 27070280),
   (6454, true, 826686, 5, 737186184),
   (6461, true, 3211117, 9, 5677254856),
   (6485, false, 5476, 17, 138687618),
   (6486, true, 6768, 1, 159048),
   (6494, true, 429777, 8, 71729511),
   (6495, true, 276823875900625, 132867, 4192136975045682338500),
   (6501, false, 6564228, 181, 545409591606),
   (6510, true, 176890, 3, 70197400),
   (6511, true, 6941457, 32, 5089348089),
   (6519, true, 771432384, 185, 20510586334152),
   (6529, true, 168420411780721, 128743, 1674805875712374153840),
   (6531, true, 5475603, 11, 12678772932),
   (6541, false, 6975, 28, 428284065),
   (6545, true, 7225, 1, 260100),
   (6555, false, 1734605, 567, 2775485505500),
   (6565, false, 324, 1, 118026),
   (6567, true, 61017, 1, 14984640),
   (6574, true, 1137302, 13, 259304856),
   (6589, true, 3946811, 7, 7814685780),
   (6594, true, 99372, 1, 31256316)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 26 := rfl

end CongruentPoints36

#print axioms CongruentPoints36.on_curve
#print axioms CongruentPoints36.indep
#print axioms CongruentPoints36.count
