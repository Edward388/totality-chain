/-
  bsd/CongruentPoints155.lean — T39 goal G216: points for congruent curves in 29801–30000 with Tunnell A = 2B
  (n = 29807, 29809, 29815, 29829, 29830, 29854, 29859, 29865, 29866, 29883, 29905, 29915, 29954, 29958, 29967, 29973, 29986), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints155
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (29807, true, 447111025, 49, 9332265906480),
   (29809, true, 29308412809, 935, 2296027451268252),
   (29815, true, 132250529, 44, 1368376695183),
   (29829, true, 54307560036030625, 248482, 12648544445742526378038025),
   (29830, true, 46833100, 27, 283855419100),
   (29854, true, 451784653, 67, 9170576226063),
   (29859, true, 2677357, 3, 4358737196),
   (29865, true, 31740, 1, 1914750),
   (29866, false, 760384, 149, 578183637360),
   (29883, false, 60543, 2, 25359705),
   (29905, true, 37290575773201, 562, 227718660002488883601),
   (29915, true, 931225, 2, 891182325),
   (29954, false, 15842, 1, 3199728),
   (29958, false, 546448899, 1465, 1502959085635401),
   (29967, true, 2453248, 9, 557098640),
   (29973, true, 31827, 1, 1909620),
   (29986, true, 128122, 1, 44586456)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 17 := rfl

end CongruentPoints155

#print axioms CongruentPoints155.on_curve
#print axioms CongruentPoints155.indep
#print axioms CongruentPoints155.count
