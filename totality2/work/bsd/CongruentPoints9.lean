/-
  bsd/CongruentPoints9.lean — T39 goal G60: points for congruent curves in 1201–1400 with Tunnell A = 2B
  (n = 1201, 1205, 1217, 1221, 1222, 1230, 1239, 1241, 1245, 1246, 1249, 1254, 1261, 1271, 1282, 1285, 1295, 1302, 1309, 1311, 1321, 1326, 1330, 1333, 1334, 1335, 1339, 1346, 1351, 1358, 1365, 1379, 1383, 1387, 1391, 1393, 1397, 1398), found by the C quartic search bsd_quartic.c (box 2000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints9
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (1201, true, 1442401, 7, 1730881200),
   (1205, true, 8405, 1, 762600),
   (1217, false, 2262016, 65, 6944775648),
   (1221, true, 395641, 14, 198169595),
   (1222, false, 27786772, 151, 10844253420),
   (1230, true, 75645, 1, 20802375),
   (1239, true, 2486512, 37, 2866985884),
   (1241, true, 2809, 1, 133560),
   (1245, false, 218405, 89, 4607593100),
   (1246, true, 3362, 1, 181056),
   (1249, false, 101761, 17, 110476080),
   (1254, true, 786258, 7, 695052072),
   (1261, true, 61222878495025, 211494, 186284162921613590015),
   (1271, true, 42025, 4, 7539285),
   (1282, true, 410881, 10, 250226529),
   (1285, true, 2016187005625, 8358, 2859995528061329125),
   (1295, true, 1369, 1, 16428),
   (1302, true, 282534, 5, 149177952),
   (1309, true, 907137, 26, 190196391),
   (1311, true, 1863, 1, 57132),
   (1321, true, 2151197161, 721, 94554453112680),
   (1326, true, 67626, 1, 17582760),
   (1330, true, 19845, 1, 2789325),
   (1333, true, 1315516, 15, 1469105686),
   (1334, false, 406847, 48, 1943189983),
   (1335, true, 177555625, 53, 2365400966500),
   (1339, true, 142129, 6, 50406785),
   (1346, false, 7056, 17, 32670120),
   (1351, true, 59248, 3, 14114548),
   (1358, true, 229842, 1, 110188560),
   (1365, true, 2835, 1, 132300),
   (1379, true, 38809, 2, 7567755),
   (1383, true, 49990252225, 2783, 10917474874538860),
   (1387, true, 3330625, 48, 1712873825),
   (1391, true, 515715005689, 14214, 310530487194798715),
   (1393, true, 970225, 1, 955670640),
   (1397, true, 2475, 1, 101640),
   (1398, false, 167042, 11, 10901080)]

theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
theorem count : pts.length = 38 := rfl

end CongruentPoints9

#print axioms CongruentPoints9.on_curve
#print axioms CongruentPoints9.indep
#print axioms CongruentPoints9.count
