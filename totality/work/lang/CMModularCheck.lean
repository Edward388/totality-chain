/-
  lang/CMModularCheck — T43, cycle 272: modularity checks for the CM curves 32a and 36a.

    32a  y² = x³ − x   ↔  η(4z)²η(8z)² = q Π (1 − q^{4n})²(1 − q^{8n})²     every prime 2 < p < 200
    36a  y² = x³ + 1   ↔  η(6z)⁴      = q Π (1 − q^{6n})⁴                    every prime 3 < p < 200
  The coefficient of q^p equals p + 1 − #E(𝔽_p) (projective count: affine solutions + 1), by evaluation (rfl).
  With CMModular / SignCM3 (32a) and CubicSign / CubeAp (36a), whose a_p are the Hecke-character traces, these are the
  "modularity" identities on both sides for p < 200.
  Lean 4 core only, evaluation by rfl, no axioms.
-/
import lang.Fermat27a

namespace CMModularCheck

open FTAChain FrobChain QRChain ESChain Fermat27a

def cntE (p a b : Nat) : Nat := sumTo p (fun x => sumTo p (fun y => b2n (Nat.beq ((y * y) % p) ((x * x * x + a * x + b) % p))))

/-- y² = x³ − x written as y² = x³ + (p − 1)x. -/
def ap32 (p : Nat) : Int := Int.ofNat (p + 1) - Int.ofNat (cntE p (p - 1) 0 + 1)
def ap36 (p : Nat) : Int := Int.ofNat (p + 1) - Int.ofNat (cntE p 0 1 + 1)

def prodK (k : Nat) : Nat → List Int → List Int
  | 0, l => l
  | n + 1, l => prodK k n (mul1m (k * (n + 1)) (mul1m (k * (n + 1)) l))

def eta32 (N : Nat) : List Int := prodK 8 N (prodK 4 N (oneS N))
def eta36 (N : Nat) : List Int := prodK 6 N (prodK 6 N (oneS N))

def coef32 (p : Nat) : Int := nth (eta32 200) (p - 1)
def coef36 (p : Nat) : Int := nth (eta36 200) (p - 1)

def odd200 : List Nat :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83,
   89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179,
   181, 191, 193, 197, 199]
def big200 : List Nat :=
  [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83,
   89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179,
   181, 191, 193, 197, 199]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
/-- **32a is modular at every odd prime p < 200.** -/
theorem modular_32a : odd200.map coef32 = odd200.map ap32 := by rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
/-- **36a is modular at every prime 3 < p < 200.** -/
theorem modular_36a : big200.map coef36 = big200.map ap36 := by rfl

end CMModularCheck

#print axioms CMModularCheck.modular_32a
#print axioms CMModularCheck.modular_36a
