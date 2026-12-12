/-
  hodge/SurfaceCount.lean — T41 cycle 98: the number of Hodge characters of the Fermat surface X_m^2 for
  gcd(m, 6) = 1, m ≤ 31: exactly 3(m − 1)(m − 2) — Aoki–Shioda's Picard number ρ(X_m^2) = 3(m−1)(m−2) + 1
  (the +1 is the hyperplane class). Counted over ordered characters (a₀, a₁, a₂, a₃), aᵢ ∈ [1, m), Σaᵢ ≡ 0,
  by rfl (compiled on Kamiak).
-/
import hodge.StdAll

namespace SurfaceCount
open FermatGens StdAll

def isH (m : Nat) (U : List Nat) (a b c : Nat) : Nat :=
  let d := (m * m * 3 - (a + b + c)) % m
  if d = 0 then 0 else if hodgeB m U [a, b, c, d] then 1 else 0

def count (m : Nat) : Nat :=
  let U := units m
  (List.range m).foldl (fun s a => (List.range m).foldl (fun s b => (List.range m).foldl (fun s c =>
    if a = 0 ∨ b = 0 ∨ c = 0 then s else s + isH m U a b c) s) s) 0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem count_5 : count 5 = 3 * (5 - 1) * (5 - 2) := rfl
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem count_7 : count 7 = 3 * (7 - 1) * (7 - 2) := rfl
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem count_11 : count 11 = 3 * (11 - 1) * (11 - 2) := rfl
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem count_13 : count 13 = 3 * (13 - 1) * (13 - 2) := rfl
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem count_17 : count 17 = 3 * (17 - 1) * (17 - 2) := rfl
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem count_19 : count 19 = 3 * (19 - 1) * (19 - 2) := rfl
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem count_23 : count 23 = 3 * (23 - 1) * (23 - 2) := rfl
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem count_25 : count 25 = 3 * (25 - 1) * (25 - 2) := rfl
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem count_29 : count 29 = 3 * (29 - 1) * (29 - 2) := rfl
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem count_31 : count 31 = 3 * (31 - 1) * (31 - 2) := rfl

end SurfaceCount

#print axioms SurfaceCount.count_5
#print axioms SurfaceCount.count_7
#print axioms SurfaceCount.count_11
#print axioms SurfaceCount.count_13
#print axioms SurfaceCount.count_17
#print axioms SurfaceCount.count_19
#print axioms SurfaceCount.count_23
#print axioms SurfaceCount.count_25
#print axioms SurfaceCount.count_29
#print axioms SurfaceCount.count_31
