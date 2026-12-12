/-
  bsd/Rank2Heeg55.lean — T39 goal G854c (route j): rank >= 2 for 4 congruent curves E_n (n from 195674 to 198049,
  root number +1, missing from earlier Rank2/3/4Cert files) from two points each whose 2-descent images are
  independent of each other and of the torsion images (as Rank2Cert). Points were found by PARI/GP ellrank (effort 3) on the curves Y^2 = X^3 - 6snX^2 + n^2X (s = ±1) 2-isogenous through (±n, 0), mapped by the dual isogeny,
  on Kamiak, a2_r2j 32005828 (search only); every check below is by rfl in Lean 4 core. All tested integers are below
  2^256 (isqrtGo fuel).
-/
import bsd.Rank2Cert

namespace Rank2Heeg55
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (195674, (true, 8347698, 1, 24111861912), (false, 219558581502621097110759244473282904074045062759096659775, 35744382838402678916878524, 1771701970736275788891418392379831280548750756688304596040795770860207066664154275105)),
   (196034, (true, 5770172738, 97, 415314894042048), (true, 735337431956275476658340530231237350213227709533113, 59011859105196803219382, 7410692564804584780520836399663912623145680300544098153925080143822051606413)),
   (196522, (true, 6249311837879757574225, 54263058, 491901880764036563241633794956985), (true, 17466341036537895686332098115871402833, 6780777602126544, 62469476744894828771046048581101120685789644257434237095)),
   (198049, (true, 9325929361, 144, 808590522956615), (true, 264793948249273100193825412177, 578029092012, 131934826550591521492339873816514110669601881))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Heeg55

#print axioms Rank2Heeg55.on_curve
#print axioms Rank2Heeg55.indep
#print axioms Rank2Heeg55.count
