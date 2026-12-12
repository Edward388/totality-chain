/-
  bsd/CongruentPoints238.lean — T39 goal G308: points for congruent curves in 46401–46600 with Tunnell A = 2B
  (n = 46434, 46438, 46455, 46483, 46486, 46493, 46506, 46515, 46531, 46534, 46535, 46541, 46561, 46563, 46574, 46590, 46595), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints238
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (46434, true, 142572, 1, 50898204),
   (46438, true, 3343750, 1, 6113766000),
   (46455, true, 218880, 1, 100069200),
   (46483, false, 120787, 17, 4668577080),
   (46486, true, 60236, 1, 9401700),
   (46493, true, 57475, 1, 8100840),
   (46506, true, 272322, 1, 140022216),
   (46515, true, 47099760, 11, 320925989700),
   (46531, true, 16046659, 17, 35073561480),
   (46534, true, 3472666, 7, 4880918400),
   (46535, true, 469225, 3, 144932300),
   (46541, true, 27704259, 7, 145326033600),
   (46561, false, 32400, 1, 6019020),
   (46563, true, 3442857, 8, 3199138965),
   (46574, true, 2208834, 5, 2789667552),
   (46590, true, 6693360, 7, 16278391800),
   (46595, true, 1751004025, 82, 72088323735675)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 17 := rfl

end CongruentPoints238

#print axioms CongruentPoints238.on_curve
#print axioms CongruentPoints238.indep
#print axioms CongruentPoints238.count
