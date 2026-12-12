/-
  bsd/CongruentPoints169.lean — T39 goal G231: points for congruent curves in 32601–32800 with Tunnell A = 2B
  (n = 32606, 32610, 32615, 32623, 32630, 32631, 32633, 32645, 32655, 32662, 32663, 32677, 32718, 32729, 32734, 32745, 32754, 32757, 32766, 32770, 32773), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints169
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (32606, true, 37538, 1, 3603648),
   (32610, false, 33819210, 247, 11568143802600),
   (32615, true, 4177941769, 183, 260657877334328),
   (32623, true, 47014673, 32, 226834488825),
   (32630, true, 8190130, 3, 23423771800),
   (32631, true, 3751969, 7, 6574604140),
   (32633, false, 27225, 1, 2968680),
   (32645, true, 89007997704025, 25438, 815745327504657981675),
   (32655, false, 1181364911, 260, 64093703387687),
   (32662, false, 23212287, 32, 116012422785),
   (32663, true, 981225, 1, 971431440),
   (32677, true, 58745169, 40, 205298366553),
   (32718, true, 71250, 1, 16894800),
   (32729, true, 34983, 1, 2310672),
   (32734, false, 193492, 17, 4160423748),
   (32745, false, 2537649, 13, 7834004424),
   (32754, true, 1124554, 1, 1192027240),
   (32757, true, 139571848286809, 9490, 1648540835808260438123),
   (32766, true, 33282, 1, 1065024),
   (32770, true, 1851505, 4, 2416214025),
   (32773, false, 389077, 7, 971837880)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 21 := rfl

end CongruentPoints169

#print axioms CongruentPoints169.on_curve
#print axioms CongruentPoints169.indep
#print axioms CongruentPoints169.count
