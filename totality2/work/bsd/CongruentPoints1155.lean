/-
  bsd/CongruentPoints1155.lean — T39 goal G900: points for congruent curves in 229801–230000 with Tunnell A = 2B
  (n = 229803, 229805, 229845, 229861, 229909, 229918, 229999), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1155
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (229803, true, 127525413, 23, 435097977840),
   (229805, true, 367969626025, 22, 223212204797865075),
   (229845, false, 178695, 2, 381231675),
   (229861, true, 1014613609, 34, 31190480056365),
   (229909, false, 1620709, 7, 14192638200),
   (229918, true, 22260741260641, 1770, 104974050139338119311),
   (229999, true, 82248562396, 535, 14140364439507306)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 7 := rfl

end CongruentPoints1155

#print axioms CongruentPoints1155.on_curve
#print axioms CongruentPoints1155.indep
#print axioms CongruentPoints1155.count
