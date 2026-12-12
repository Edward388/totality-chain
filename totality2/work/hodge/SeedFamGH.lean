/-
  hodge/SeedFamGH.lean — T41 cycle 1882 (goal G864, instances): two families of balanced indecomposable length-5 seeds
  at m = 36k found by the geometric-triple scan (HODGE_LOG cycle 1882):
    G(m) = {1, m/6 − 1, 2m/3 + 1, 2m/3 + 2, m − 3},   H(m) = {1, m/3 + 1, 2m/3 + 1, m/2 + 3, m − 6}
  (1, r, r² with r = m/6 − 1 resp. m/3 + 1). Here bal and indec are checked by rfl for k = 1, …, 6 (m ≤ 216);
  the general proof for every k is G864.
  Lean 4 core plus hodge/Indecomp.
-/
import hodge.Indecomp

namespace SeedFamGH
open Indecomp

def G (k : Nat) : List Nat := [1, 6 * k - 1, 24 * k + 1, 24 * k + 2, 36 * k - 3]
def H (k : Nat) : List Nat := [1, 12 * k + 1, 24 * k + 1, 18 * k + 3, 36 * k - 6]
def ks : List Nat := [1, 2, 3, 4, 5, 6]

set_option maxRecDepth 100000 in
theorem g_bal : ks.all (fun k => bal (36 * k) (G k)) = true := rfl
set_option maxRecDepth 100000 in
theorem h_bal : ks.all (fun k => bal (36 * k) (H k)) = true := rfl
set_option maxRecDepth 200000 in
theorem g_indec : ks.all (fun k => indec (36 * k) (G k)) = true := rfl
set_option maxRecDepth 200000 in
theorem h_indec : ks.all (fun k => indec (36 * k) (H k)) = true := rfl
theorem g36 : G 1 = [1, 5, 25, 26, 33] := rfl
theorem h36 : H 1 = [1, 13, 25, 21, 30] := rfl

end SeedFamGH

#print axioms SeedFamGH.g_bal
#print axioms SeedFamGH.h_bal
#print axioms SeedFamGH.g_indec
#print axioms SeedFamGH.h_indec
#print axioms SeedFamGH.g36
#print axioms SeedFamGH.h36
