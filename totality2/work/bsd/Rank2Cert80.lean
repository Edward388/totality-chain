/-
  bsd/Rank2Cert80.lean — T39 cycle 428 (goal G143): rank ≥ 2 for 8 of the 10 congruent curves in 16601–16800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert80
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (16610, (true, 80190, 1, 22215600), (true, 28875924790, 569, 4821018883323000)),
   (16666, (false, 9391226, 31, 39758169360), (true, 162561369721, 140, 65542823773035981)),
   (16674, (true, 28812, 1, 3988404), (false, 42350, 13, 579834640)),
   (16705, (true, 1651225, 7, 1842767100), (true, 3021398339089, 5267, 5189703377541575412)),
   (16714, (true, 112201082, 53, 1079438523744), (true, 14855200716539569, 266798, 1804764341606726918346825)),
   (16761, (true, 124014639, 43, 1337232135960), (true, 169818350284969, 91014, 1274256889992068229325)),
   (16771, (true, 139589404, 75, 1215590116958), (true, 78889413498543649, 145950, 22157646935415389154344393)),
   (16786, (false, 52983, 2, 9493701), (false, 76849542, 83, 757492407672))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 8 := rfl

end Rank2Cert80

#print axioms Rank2Cert80.on_curve
#print axioms Rank2Cert80.indep
#print axioms Rank2Cert80.count
