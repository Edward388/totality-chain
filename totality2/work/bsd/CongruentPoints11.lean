/-
  bsd/CongruentPoints11.lean — T39 goal G62: points for congruent curves in 1601–1800 with Tunnell A = 2B
  (n = 1605, 1610, 1614, 1615, 1630, 1631, 1633, 1635, 1645, 1649, 1651, 1653, 1659, 1662, 1669, 1670, 1677, 1679, 1695, 1705, 1711, 1717, 1727, 1731, 1735, 1745, 1749, 1751, 1762, 1770, 1774, 1785, 1794, 1799), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints11
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (1605, true, 4636845, 1, 9984672900),
   (1610, true, 259210, 9, 114052400),
   (1614, false, 8915766, 145, 97765740648),
   (1615, false, 636804, 101, 13136917794),
   (1630, false, 873620, 81, 9962423900),
   (1631, true, 380023, 3, 234094168),
   (1633, false, 947807, 36, 1842223985),
   (1635, true, 11881, 2, 1081171),
   (1645, false, 581405, 23, 493699800),
   (1649, true, 351649, 7, 202948320),
   (1651, true, 3757, 1, 206856),
   (1653, false, 888125, 57, 4991587300),
   (1659, true, 917427, 13, 836693424),
   (1662, true, 920748, 23, 262413180),
   (1669, false, 476100, 17, 53365290),
   (1670, false, 2191220, 41, 2597588700),
   (1677, true, 105625, 6, 28168075),
   (1679, true, 234623, 7, 106430568),
   (1695, true, 12769, 1, 1430128),
   (1705, true, 7225, 2, 202725),
   (1711, true, 5624003959, 1137, 387772932563380),
   (1717, true, 29307473, 38, 158091272625),
   (1727, true, 1730976025, 858, 48873637762955),
   (1731, true, 332929, 4, 191434175),
   (1735, true, 13076938602025, 37827, 46428906365921916100),
   (1745, true, 121801, 6, 36418499),
   (1749, true, 2475, 1, 87120),
   (1751, true, 7497, 1, 631176),
   (1762, true, 776161, 20, 286403409),
   (1770, true, 3645, 1, 192375),
   (1774, true, 351122, 7, 201582576),
   (1785, true, 7225, 2, 93925),
   (1794, true, 2028, 1, 42588),
   (1799, true, 3031081, 41, 357462120)]

theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
theorem count : pts.length = 34 := rfl

end CongruentPoints11

#print axioms CongruentPoints11.on_curve
#print axioms CongruentPoints11.indep
#print axioms CongruentPoints11.count
