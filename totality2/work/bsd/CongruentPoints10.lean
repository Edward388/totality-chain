/-
  bsd/CongruentPoints10.lean — T39 goal G61: points for congruent curves in 1401–1600 with Tunnell A = 2B
  (n = 1405, 1406, 1411, 1415, 1419, 1430, 1434, 1443, 1446, 1455, 1462, 1463, 1469, 1479, 1482, 1493, 1495, 1501, 1510, 1511, 1513, 1517, 1518, 1526, 1534, 1541, 1542, 1551, 1561, 1565, 1567, 1581, 1582, 1590, 1591, 1595, 1598, 1599), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints10
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (1405, true, 2205, 1, 79800),
   (1406, true, 13357, 3, 494209),
   (1411, true, 395641, 16, 101530035),
   (1415, true, 343917025, 321, 5776414774100),
   (1419, true, 5547, 1, 399384),
   (1430, true, 31850, 1, 5678400),
   (1434, true, 28812, 1, 4884516),
   (1443, false, 1166400, 277, 119570907240),
   (1446, true, 1458, 1, 7128),
   (1455, true, 3659901180, 263, 221329743166350),
   (1462, true, 62866, 5, 12824664),
   (1463, true, 3388, 1, 177870),
   (1469, true, 1573, 1, 22308),
   (1479, true, 7225, 1, 601120),
   (1482, true, 212268, 1, 97794900),
   (1493, false, 188356, 25, 396639978),
   (1495, true, 628849, 17, 362340732),
   (1501, true, 10051, 1, 996360),
   (1510, true, 1690, 1, 31200),
   (1511, true, 1142761, 7, 1219044840),
   (1513, true, 2289169, 35, 2032782072),
   (1517, false, 16559757, 239, 346122189120),
   (1518, true, 9787558, 63, 24131393000),
   (1526, false, 2527, 16, 19637583),
   (1534, false, 43732, 113, 4096196988),
   (1541, true, 77372, 7, 4694346),
   (1542, false, 116162, 17, 146634040),
   (1551, true, 61306377, 167, 340161603804),
   (1561, true, 94192, 3, 28584836),
   (1565, false, 1162084, 61, 6151323486),
   (1567, true, 2640625, 41, 300846000),
   (1581, true, 1323297, 2, 1522232649),
   (1582, true, 3150, 1, 152880),
   (1590, true, 70225, 4, 17345575),
   (1591, true, 34225, 1, 6324780),
   (1595, true, 3115225, 38, 3702290475),
   (1598, true, 25857, 4, 619905),
   (1599, true, 2825761, 33, 3741031880)]

theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
theorem count : pts.length = 38 := rfl

end CongruentPoints10

#print axioms CongruentPoints10.on_curve
#print axioms CongruentPoints10.indep
#print axioms CongruentPoints10.count
