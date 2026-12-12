/-
  bsd/Rank2Heeg22.lean — T39 cycle 1902 (goal G854c): rank >= 2 for 5 congruent curves E_n (n from 65458 to 123338,
  root number +1, missing from earlier Rank2/3/4Cert files) from two points each whose 2-descent images are
  independent of each other and of the torsion images (as Rank2Cert). Points were found by PARI/GP ell2cover 2-coverings with hyperellratpoints (height 10^6) on Kamiak
  (search only); every check below is by rfl in Lean 4 core. All tested integers are below 2^256 (isqrtGo fuel).
-/
import bsd.Rank2Cert

namespace Rank2Heeg22
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (65458, (true, 1045458, 1, 1066858800), (false, 105364429963847755749354356724023, 40246725850138, 121645844905268447624030835825535152398052717285)),
   (66027, (false, 57600, 1, 7746480), (true, 3149723712165839022078007167025, 6743386211882, 1689253194627112958546819348320509346378304255)),
   (68209, (true, 150311057070705639559201, 1416930617, 24025227608612251923990496687954080), (true, 2056064469703007471637764873355025, 70903133859264, 91924157173561069300584502966954640315494320580615)),
   (82691, (false, 90253627807, 1604, 57878157151355247), (true, 191964400686390570377627755964761, 21068053096514, 2610622146199962511627892357107003820509919735445)),
   (123338, (true, 215554523350, 1031, 79438619508404640), (false, 1034307231480990022710041408820323, 157856491582111, 93077790884749010167096970102035181348852098871655))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 5 := rfl

end Rank2Heeg22

#print axioms Rank2Heeg22.on_curve
#print axioms Rank2Heeg22.indep
#print axioms Rank2Heeg22.count
