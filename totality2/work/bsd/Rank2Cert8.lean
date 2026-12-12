/-
  bsd/Rank2Cert8.lean — T39 cycle 330 (goal G65): rank ≥ 2 for 9 of the 10 congruent curves in 2201–2400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert8
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (2201, (true, 10001344, 55, 23601921672), (true, 2555201401, 799, 107880262449960)),
   (2249, (true, 29929, 2, 4938285), (true, 15345511129, 786, 1893147856099435)),
   (2257, (false, 665856, 25, 1014763728), (false, 2325625, 73, 17995872300)),
   (2282, (true, 6429698, 31, 15326061960), (false, 120127, 8, 28789215)),
   (2298, (true, 5202, 1, 336600), (false, 37666858487, 6566, 17783983145387845)),
   (2306, (true, 722402, 7, 606442656), (true, 17392244500801, 49764, 68511196863395556895)),
   (2329, (true, 469225, 9, 294297920), (true, 2873, 1, 90168)),
   (2337, (true, 133209, 5, 43692552), (true, 157676497225, 7859, 25199134216624160)),
   (2379, (true, 48841, 2, 10587005), (true, 93025, 2, 28223785))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 9 := rfl

end Rank2Cert8

#print axioms Rank2Cert8.on_curve
#print axioms Rank2Cert8.indep
#print axioms Rank2Cert8.count
