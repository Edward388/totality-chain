/-
  lang/HeckeCheck11 — T43, cycle 348: the η-product of 11a is a Hecke eigenform, coefficientwise for n < 200 (the first non-CM case).

  f = η(z)²η(11z)² = q Π (1 − qⁿ)²(1 − q¹¹ⁿ)² with coefficients a(n), n < 200 (ESChain.etaProd):
    c11_eq     the coefficient list equals an explicit literal list (one evaluation, rfl)
    mult11     a(mn) = a(m)a(n) for all 200 coprime pairs m, n ≥ 2, mn < 200
    hecke11    a(p²) = a(p)² − p for the good primes p ≤ 13
    hecke11_3  a(p³) = a(p)a(p²) − p·a(p) for p = 2, 3, 5
    bad11      a(121) = a(11)² (the bad prime: a(11ᵏ) = a(11)ᵏ, here a(11) = 1)
  With ESChain.modular_check_fast (a(p) = p + 1 − #E(𝔽_p)) these are the Hecke relations of the newform attached to 11a.
  Lean 4 core only, evaluation by rfl, no axioms. (Kamiak: c11_eq is slow.)
-/
import ESChain

namespace HeckeCheck11

open FTAChain FrobChain QRChain ESChain

def get (l : List Int) (n : Nat) : Int := nth l (n - 1)

def c11 : List Int := [1,-2,-1,2,1,2,-2,0,-2,-2,1,-2,4,4,-1,-4,-2,4,0,2,2,-2,-1,0,-4,-8,5,-4,0,2,7,8,-1,4,-2,-4,3,0,-4,0,-8,-4,-6,2,-2,2,8,4,-3,8,2,8,-6,-10,1,0,0,0,5,-2,12,-14,4,-8,4,2,-7,-4,1,4,-3,0,4,-6,4,0,-2,8,-10,-4,1,16,-6,4,-2,12,0,0,15,4,-8,-2,-7,-16,0,-8,-7,6,-2,-8,2,-4,-16,0,2,12,18,10,10,-2,-3,8,9,0,-1,0,-8,-10,4,0,1,-24,8,14,-9,-8,8,0,6,-8,-18,-2,0,14,5,0,-7,-2,10,-4,-8,6,4,8,0,-8,3,6,-10,-8,2,0,4,4,7,-8,-7,20,6,8,2,-2,4,-16,-1,12,-12,0,3,4,0,-12,-6,0,8,-4,-5,-30,-15,-4,7,16,-12,0,3,14,-2,16,-10,0,17,8,4,14,-4,-6,-2,4,0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem c11_eq : (List.range 199).map (fun n => nth (etaProd 200) n) = c11 := by rfl

def pairs11 : List (Nat × Nat) := [(2, 3), (2, 5), (2, 7), (2, 9), (2, 11), (2, 13), (2, 15), (2, 17), (2, 19), (2, 21), (2, 23), (2, 25), (2, 27), (2, 29), (2, 31), (2, 33), (2, 35), (2, 37), (2, 39), (2, 41), (2, 43), (2, 45), (2, 47), (2, 49), (2, 51), (2, 53), (2, 55), (2, 57), (2, 59), (2, 61), (2, 63), (2, 65), (2, 67), (2, 69), (2, 71), (2, 73), (2, 75), (2, 77), (2, 79), (2, 81), (2, 83), (2, 85), (2, 87), (2, 89), (2, 91), (2, 93), (2, 95), (2, 97), (2, 99), (3, 4), (3, 5), (3, 7), (3, 8), (3, 10), (3, 11), (3, 13), (3, 14), (3, 16), (3, 17), (3, 19), (3, 20), (3, 22), (3, 23), (3, 25), (3, 26), (3, 28), (3, 29), (3, 31), (3, 32), (3, 34), (3, 35), (3, 37), (3, 38), (3, 40), (3, 41), (3, 43), (3, 44), (3, 46), (3, 47), (3, 49), (3, 50), (3, 52), (3, 53), (3, 55), (3, 56), (3, 58), (3, 59), (3, 61), (3, 62), (3, 64), (3, 65), (4, 5), (4, 7), (4, 9), (4, 11), (4, 13), (4, 15), (4, 17), (4, 19), (4, 21), (4, 23), (4, 25), (4, 27), (4, 29), (4, 31), (4, 33), (4, 35), (4, 37), (4, 39), (4, 41), (4, 43), (4, 45), (4, 47), (4, 49), (5, 6), (5, 7), (5, 8), (5, 9), (5, 11), (5, 12), (5, 13), (5, 14), (5, 16), (5, 17), (5, 18), (5, 19), (5, 21), (5, 22), (5, 23), (5, 24), (5, 26), (5, 27), (5, 28), (5, 29), (5, 31), (5, 32), (5, 33), (5, 34), (5, 36), (5, 37), (5, 38), (5, 39), (6, 7), (6, 11), (6, 13), (6, 17), (6, 19), (6, 23), (6, 25), (6, 29), (6, 31), (7, 8), (7, 9), (7, 10), (7, 11), (7, 12), (7, 13), (7, 15), (7, 16), (7, 17), (7, 18), (7, 19), (7, 20), (7, 22), (7, 23), (7, 24), (7, 25), (7, 26), (7, 27), (8, 9), (8, 11), (8, 13), (8, 15), (8, 17), (8, 19), (8, 21), (8, 23), (9, 10), (9, 11), (9, 13), (9, 14), (9, 16), (9, 17), (9, 19), (9, 20), (9, 22), (10, 11), (10, 13), (10, 17), (10, 19), (11, 12), (11, 13), (11, 14), (11, 15), (11, 16), (11, 17), (11, 18), (12, 13), (13, 14), (13, 15)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem mult11 : pairs11.map (fun q => get c11 (q.1 * q.2)) = pairs11.map (fun q => get c11 q.1 * get c11 q.2) := by rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem hecke11 : ([2, 3, 5, 7, 13] : List Nat).map (fun p => get c11 (p * p))
    = ([2, 3, 5, 7, 13] : List Nat).map (fun p => get c11 p * get c11 p - Int.ofNat p) := by rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem hecke11_3 : ([2, 3, 5] : List Nat).map (fun p => get c11 (p * p * p))
    = ([2, 3, 5] : List Nat).map (fun p => get c11 p * get c11 (p * p) - Int.ofNat p * get c11 p) := by rfl

theorem bad11 : get c11 121 = get c11 11 * get c11 11 := by rfl

end HeckeCheck11

#print axioms HeckeCheck11.c11_eq
#print axioms HeckeCheck11.mult11
#print axioms HeckeCheck11.hecke11
#print axioms HeckeCheck11.hecke11_3
#print axioms HeckeCheck11.bad11
