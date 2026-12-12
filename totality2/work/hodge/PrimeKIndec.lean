/-
  hodge/PrimeKIndec.lean — T41 cycle 917 (goal G612, finite part): for the μ_q-orbit characters
    QFam(q, k, a) = [a + i·k (i < q)] ⊔ [qk − qa]   at m = qk,
  every member with k prime, q < k is indecomposable, for the ranges certified here by rfl:
    q = 4: k = 5, 7, 11, 13;   q = 5: k = 7, 11, 13;   q = 6: k = 7, 11;   q = 7: k = 11.
  Computation (Python): the same holds for q = 4, 5 (k < 40) and q = 6, 8 (k < 25).

  Lean 4 core plus hodge/QFam (gl), hodge/Indecomp (indec), rfl.
-/
import hodge.QFam

namespace PrimeKIndec
open Indecomp PermSum

def qchar (q k a : Nat) : List Nat := gl (fun i => a + i * k) q ++ [q * k - q * a]

def allIndec (q k : Nat) : Bool := (List.range' 1 (k - 1)).all (fun a => indec (q * k) (qchar q k a))

set_option maxRecDepth 200000 in
theorem q4 : [5, 7, 11, 13].all (allIndec 4) = true := rfl
set_option maxRecDepth 200000 in
theorem q5 : [7, 11, 13].all (allIndec 5) = true := rfl
set_option maxRecDepth 200000 in
theorem q6 : [7, 11].all (allIndec 6) = true := rfl
set_option maxRecDepth 200000 in
theorem q7 : [11].all (allIndec 7) = true := rfl

end PrimeKIndec

#print axioms PrimeKIndec.q4
#print axioms PrimeKIndec.q5
#print axioms PrimeKIndec.q6
#print axioms PrimeKIndec.q7
