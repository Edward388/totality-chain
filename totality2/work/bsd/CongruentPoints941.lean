/-
  bsd/CongruentPoints941.lean — T39 goal G879: points for congruent curves in 187001–187200 with Tunnell A = 2B
  (n = 187005, 187007, 187013, 187026, 187042, 187055, 187059, 187094, 187151, 187153, 187166, 187170, 187195), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints941
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (187005, true, 166962705, 4, 2157046266375),
   (187007, false, 184900, 1, 12036990),
   (187013, true, 748225, 2, 13916985),
   (187026, true, 3133452, 1, 5536809684),
   (187042, false, 115600, 1, 49994280),
   (187055, true, 1762255, 1, 2326176600),
   (187059, true, 1184109, 1, 1272329640),
   (187094, true, 16871152321, 78, 2186383767227135),
   (187151, true, 14386849, 7, 42046770480),
   (187153, true, 2887705455625, 489, 4906560756800946700),
   (187166, true, 293132, 1, 122143476),
   (187170, true, 684030, 1, 544143600),
   (187195, true, 105546137809225, 13618, 1024003657671499902525)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints941

#print axioms CongruentPoints941.on_curve
#print axioms CongruentPoints941.indep
#print axioms CongruentPoints941.count
