/-
  hodge/Unreached140.lean — T41 cycle 401 (goal G46, m = 140): the unreached characters of length 6 at m = 140
  (Kamiak a2_reach128, all_140.jsonl): 114 characters in 7 Galois orbits (sizes 24, 24, 24, 24, 6, 6, 6). Six orbits
  (108 characters) are irreducible; the orbit of [2, 58, 70, 86, 90, 114] (6 characters, containing m/2 = 70) is
  reducible (indec fails on all 6). One orbit (24) is the first pair family AP(a) + (2q + 4a, 4q − 8a), q = 35, a = 1.
-/
import hodge.Unreached80

namespace Unreached140
open Orbits Indecomp OrbitDecomp Unreached80

def reps140 : List (List Nat) :=
  [[1, 36, 71, 106, 74, 132], [1, 58, 71, 86, 90, 114], [2, 12, 86, 90, 114, 116], [2, 40, 48, 84, 122, 124],
   [2, 40, 58, 86, 114, 120], [2, 45, 58, 86, 114, 115], [2, 58, 70, 86, 90, 114]]

set_option maxRecDepth 400000 in
theorem size140 : Nat.beq (union 140 reps140).length 114 = true := rfl

set_option maxRecDepth 400000 in
theorem irr140 : (union 140 (reps140.take 6)).all (indec 140) = true := rfl

set_option maxRecDepth 400000 in
theorem red140 : (union 140 [[2, 58, 70, 86, 90, 114]]).all (fun c => !(indec 140 c)) = true := rfl

set_option maxRecDepth 400000 in
theorem size140red : Nat.beq (union 140 [[2, 58, 70, 86, 90, 114]]).length 6 = true := rfl

set_option maxRecDepth 400000 in
theorem fam140 : Nat.beq (union 140 [[1, 35 + 1, 70 + 1, 105 + 1, 70 + 4, 140 - 8]]).length 24 = true := rfl

set_option maxRecDepth 400000 in
theorem ap140 : (union 140 [[1, 36, 71, 106, 74, 132]]).all (hasAP 140) = true := rfl

/-- the reducible orbit splits as {m/2} ⊔ a balanced length-5 character (gcd 2, i.e. from m = 70) -/
theorem split140 : bal 140 [70] = true ∧ bal 140 [2, 58, 86, 90, 114] = true := ⟨rfl, rfl⟩

end Unreached140

#print axioms Unreached140.size140
#print axioms Unreached140.irr140
#print axioms Unreached140.red140
#print axioms Unreached140.size140red
#print axioms Unreached140.fam140
#print axioms Unreached140.ap140
#print axioms Unreached140.split140
