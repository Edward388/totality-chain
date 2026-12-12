/-
  bsd/CongruentPoints448.lean — T39 goal G680: points for congruent curves in 88401–88600 with Tunnell A = 2B
  (n = 88419, 88422, 88426, 88430, 88463, 88465, 88466, 88485, 88495, 88502, 88510, 88519, 88537, 88541, 88553, 88590), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints448
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (88419, false, 67090323, 103, 7663662023976),
   (88422, false, 61347, 1, 15772185),
   (88426, false, 103580438, 159, 22727224958464),
   (88430, false, 32724650, 29, 382033961400),
   (88463, true, 1418826411025, 1297, 1680706439112051120),
   (88465, false, 624260, 3, 390449150),
   (88466, true, 163584, 1, 55652640),
   (88485, true, 392238025, 46, 6826091414275),
   (88495, true, 8932495, 3, 26590463900),
   (88502, true, 25844913, 16, 63219528855),
   (88510, true, 133930381225, 1206, 13522818407560075),
   (88519, true, 227700967, 1, 3435953515176),
   (88537, true, 259445918655625, 29859, 3980865553006892340700),
   (88541, false, 87616, 1, 3778440),
   (88553, true, 147015625, 31, 1453568571000),
   (88590, false, 5046, 1, 6282792)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 16 := rfl

end CongruentPoints448

#print axioms CongruentPoints448.on_curve
#print axioms CongruentPoints448.indep
#print axioms CongruentPoints448.count
