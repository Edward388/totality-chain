/-
  bsd/CongruentPoints44.lean — T39 goal G98: points for congruent curves in 8001–8200 with Tunnell A = 2B
  (n = 8005, 8013, 8015, 8029, 8054, 8070, 8086, 8090, 8094, 8103, 8106, 8119, 8122, 8126, 8133, 8138, 8149, 8151, 8162, 8165, 8169, 8170, 8194), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints44
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (8005, true, 2563201, 4, 4098558399),
   (8013, false, 154587, 7, 141906780),
   (8015, true, 249273732444025, 34077, 3932890317941198782400),
   (8029, true, 174748, 3, 66511522),
   (8054, false, 5438402, 27, 5160459752),
   (8070, false, 3415104, 485, 3507989428944),
   (8086, true, 55345706, 23, 410511126480),
   (8090, false, 577600, 13, 941799600),
   (8094, true, 92271600, 89, 637439894280),
   (8103, false, 21980775, 401, 6107933192760),
   (8106, true, 37249, 2, 3538655),
   (8119, true, 32959081, 1, 189218078280),
   (8122, true, 34322, 1, 6177960),
   (8126, true, 62082657, 4, 489164003601),
   (8133, true, 1611867, 1, 2046389400),
   (8138, true, 54375244225, 1482, 11974903624734335),
   (8149, true, 2362369, 10, 3408096153),
   (8151, true, 11797500, 7, 40498222050),
   (8162, false, 6727, 2, 2620275),
   (8165, true, 238844, 1, 116658822),
   (8169, true, 151321, 3, 51449140),
   (8170, true, 9245, 1, 416025),
   (8194, false, 256, 1, 131040)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 23 := rfl

end CongruentPoints44

#print axioms CongruentPoints44.on_curve
#print axioms CongruentPoints44.indep
#print axioms CongruentPoints44.count
