/-
  hodge/APPairIrr.lean — T41 cycle 274 (goal G17, table): which pair families are irreducible.

  Lean 4 core plus hodge/Indecomp (bal, indec), rfl. For m = 4q:
    fam1 q = [1, 1+q, 1+2q, 1+3q, 2q+4, 4q−8]   (APPair1: balanced for q ≥ 3)
    fam2 q = [1, 1+q, 1+2q, 1+3q, 2q−2, 4q−2]   (APPair2: balanced for q ≥ 3)
  fam1_irr   fam1 q has no balanced splitting for every 8 ≤ q ≤ 40 (m = 32 … 160); for q ≤ 7 it splits (fam1_red)
  fam2_red   fam2 q splits for every 3 ≤ q ≤ 40 — the second family is never a new Hodge class
  So the AP(m/4) + (m/2 + 4, m − 8) characters are the irreducible ones, as in the unreached sets of m = 88, 96, 104.
-/
import hodge.Indecomp

namespace APPairIrr
open Indecomp

def fam1 (q : Nat) : List Nat := [1, 1 + q, 1 + 2 * q, 1 + 3 * q, 2 * q + 4, 4 * q - 8]
def fam2 (q : Nat) : List Nat := [1, 1 + q, 1 + 2 * q, 1 + 3 * q, 2 * q - 2, 4 * q - 2]

set_option maxRecDepth 100000 in
theorem fam1_irr : (List.range 33).all (fun i => indec (4 * (i + 8)) (fam1 (i + 8))) = true := rfl

set_option maxRecDepth 100000 in
theorem fam1_red : (List.range 5).all (fun i => !(indec (4 * (i + 3)) (fam1 (i + 3)))) = true := rfl

set_option maxRecDepth 100000 in
theorem fam2_red : (List.range 38).all (fun i => !(indec (4 * (i + 3)) (fam2 (i + 3)))) = true := rfl

end APPairIrr

#print axioms APPairIrr.fam1_irr
#print axioms APPairIrr.fam1_red
#print axioms APPairIrr.fam2_red
