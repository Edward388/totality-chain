/-
  lib/Theta11Sq.lean — T46 shared library (G2096, for agent1 T51 / G4 (b2)): the weight-2 identity
      θ(q)² = 1 + (12/5) Σ σ*(n) qⁿ + (8/5) Σ a_n qⁿ,    θ = Σ_{x,y} q^{x² + xy + 3y²},
  σ*(n) = σ(n) − 11σ(n/11), a_n the coefficients of η(z)²η(11z)², checked by the kernel for 1 ≤ n < 60 as
      8 a_n = 5 [qⁿ]θ² − 12 σ*(n).
    Q, cntBox B n     #{(x, y) : |x|, |y| ≤ B, x² + xy + 3y² = n}   (B = 11 covers n < 60: (x + y/2)² + 11y²/4 = n)
    th60, sq60        θ up to q⁵⁹ and its square (LibConvList.mulT)
    sigS n            σ*(n)
    theta_sq60        the 59 equalities
  Lean 4 core only, no axioms.
-/
import lib.EtaL11Hecke60

namespace LibTheta11Sq
open LibConvList

def Q (x y : Int) : Int := x * x + x * y + 3 * y * y

def cntRow (B : Nat) (n x : Int) : Nat → Nat
  | 0 => 0
  | j + 1 => cntRow B n x j + (if Q x ((j : Int) - (B : Int)) = n then 1 else 0)

def cntUp (B : Nat) (n : Int) : Nat → Nat
  | 0 => 0
  | i + 1 => cntUp B n i + cntRow B n ((i : Int) - (B : Int)) (2 * B + 1)

def cntBox (B : Nat) (n : Int) : Nat := cntUp B n (2 * B + 1)

def thList (B : Nat) : Nat → List Int
  | 0 => []
  | t + 1 => thList B t ++ [(cntBox B t : Int)]

def th60 : List Int := thList 11 60

def sq60 : List Int := mulT 60 th60 th60

def sigUp (n : Nat) : Nat → Nat
  | 0 => 0
  | d + 1 => sigUp n d + (if n % (d + 1) = 0 then d + 1 else 0)

def sig (n : Nat) : Int := (sigUp n n : Int)

def sigS (n : Nat) : Int := sig n - (if n % 11 = 0 then 11 * sig (n / 11) else 0)

set_option maxRecDepth 100000 in
theorem th60_head : decide (nthD th60 0 = 1 ∧ nthD th60 1 = 2 ∧ nthD th60 2 = 0 ∧ nthD th60 3 = 4 ∧ nthD th60 4 = 2 ∧ nthD th60 5 = 4) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem theta_sq60 : decide (
    8 * nthD LibEtaL11Hecke60.cs 0 = 5 * nthD sq60 1 - 12 * sigS 1 ∧
    8 * nthD LibEtaL11Hecke60.cs 1 = 5 * nthD sq60 2 - 12 * sigS 2 ∧
    8 * nthD LibEtaL11Hecke60.cs 2 = 5 * nthD sq60 3 - 12 * sigS 3 ∧
    8 * nthD LibEtaL11Hecke60.cs 3 = 5 * nthD sq60 4 - 12 * sigS 4 ∧
    8 * nthD LibEtaL11Hecke60.cs 4 = 5 * nthD sq60 5 - 12 * sigS 5 ∧
    8 * nthD LibEtaL11Hecke60.cs 5 = 5 * nthD sq60 6 - 12 * sigS 6 ∧
    8 * nthD LibEtaL11Hecke60.cs 6 = 5 * nthD sq60 7 - 12 * sigS 7 ∧
    8 * nthD LibEtaL11Hecke60.cs 7 = 5 * nthD sq60 8 - 12 * sigS 8 ∧
    8 * nthD LibEtaL11Hecke60.cs 8 = 5 * nthD sq60 9 - 12 * sigS 9 ∧
    8 * nthD LibEtaL11Hecke60.cs 9 = 5 * nthD sq60 10 - 12 * sigS 10 ∧
    8 * nthD LibEtaL11Hecke60.cs 10 = 5 * nthD sq60 11 - 12 * sigS 11 ∧
    8 * nthD LibEtaL11Hecke60.cs 11 = 5 * nthD sq60 12 - 12 * sigS 12 ∧
    8 * nthD LibEtaL11Hecke60.cs 12 = 5 * nthD sq60 13 - 12 * sigS 13 ∧
    8 * nthD LibEtaL11Hecke60.cs 13 = 5 * nthD sq60 14 - 12 * sigS 14 ∧
    8 * nthD LibEtaL11Hecke60.cs 14 = 5 * nthD sq60 15 - 12 * sigS 15 ∧
    8 * nthD LibEtaL11Hecke60.cs 15 = 5 * nthD sq60 16 - 12 * sigS 16 ∧
    8 * nthD LibEtaL11Hecke60.cs 16 = 5 * nthD sq60 17 - 12 * sigS 17 ∧
    8 * nthD LibEtaL11Hecke60.cs 17 = 5 * nthD sq60 18 - 12 * sigS 18 ∧
    8 * nthD LibEtaL11Hecke60.cs 18 = 5 * nthD sq60 19 - 12 * sigS 19 ∧
    8 * nthD LibEtaL11Hecke60.cs 19 = 5 * nthD sq60 20 - 12 * sigS 20 ∧
    8 * nthD LibEtaL11Hecke60.cs 20 = 5 * nthD sq60 21 - 12 * sigS 21 ∧
    8 * nthD LibEtaL11Hecke60.cs 21 = 5 * nthD sq60 22 - 12 * sigS 22 ∧
    8 * nthD LibEtaL11Hecke60.cs 22 = 5 * nthD sq60 23 - 12 * sigS 23 ∧
    8 * nthD LibEtaL11Hecke60.cs 23 = 5 * nthD sq60 24 - 12 * sigS 24 ∧
    8 * nthD LibEtaL11Hecke60.cs 24 = 5 * nthD sq60 25 - 12 * sigS 25 ∧
    8 * nthD LibEtaL11Hecke60.cs 25 = 5 * nthD sq60 26 - 12 * sigS 26 ∧
    8 * nthD LibEtaL11Hecke60.cs 26 = 5 * nthD sq60 27 - 12 * sigS 27 ∧
    8 * nthD LibEtaL11Hecke60.cs 27 = 5 * nthD sq60 28 - 12 * sigS 28 ∧
    8 * nthD LibEtaL11Hecke60.cs 28 = 5 * nthD sq60 29 - 12 * sigS 29 ∧
    8 * nthD LibEtaL11Hecke60.cs 29 = 5 * nthD sq60 30 - 12 * sigS 30 ∧
    8 * nthD LibEtaL11Hecke60.cs 30 = 5 * nthD sq60 31 - 12 * sigS 31 ∧
    8 * nthD LibEtaL11Hecke60.cs 31 = 5 * nthD sq60 32 - 12 * sigS 32 ∧
    8 * nthD LibEtaL11Hecke60.cs 32 = 5 * nthD sq60 33 - 12 * sigS 33 ∧
    8 * nthD LibEtaL11Hecke60.cs 33 = 5 * nthD sq60 34 - 12 * sigS 34 ∧
    8 * nthD LibEtaL11Hecke60.cs 34 = 5 * nthD sq60 35 - 12 * sigS 35 ∧
    8 * nthD LibEtaL11Hecke60.cs 35 = 5 * nthD sq60 36 - 12 * sigS 36 ∧
    8 * nthD LibEtaL11Hecke60.cs 36 = 5 * nthD sq60 37 - 12 * sigS 37 ∧
    8 * nthD LibEtaL11Hecke60.cs 37 = 5 * nthD sq60 38 - 12 * sigS 38 ∧
    8 * nthD LibEtaL11Hecke60.cs 38 = 5 * nthD sq60 39 - 12 * sigS 39 ∧
    8 * nthD LibEtaL11Hecke60.cs 39 = 5 * nthD sq60 40 - 12 * sigS 40 ∧
    8 * nthD LibEtaL11Hecke60.cs 40 = 5 * nthD sq60 41 - 12 * sigS 41 ∧
    8 * nthD LibEtaL11Hecke60.cs 41 = 5 * nthD sq60 42 - 12 * sigS 42 ∧
    8 * nthD LibEtaL11Hecke60.cs 42 = 5 * nthD sq60 43 - 12 * sigS 43 ∧
    8 * nthD LibEtaL11Hecke60.cs 43 = 5 * nthD sq60 44 - 12 * sigS 44 ∧
    8 * nthD LibEtaL11Hecke60.cs 44 = 5 * nthD sq60 45 - 12 * sigS 45 ∧
    8 * nthD LibEtaL11Hecke60.cs 45 = 5 * nthD sq60 46 - 12 * sigS 46 ∧
    8 * nthD LibEtaL11Hecke60.cs 46 = 5 * nthD sq60 47 - 12 * sigS 47 ∧
    8 * nthD LibEtaL11Hecke60.cs 47 = 5 * nthD sq60 48 - 12 * sigS 48 ∧
    8 * nthD LibEtaL11Hecke60.cs 48 = 5 * nthD sq60 49 - 12 * sigS 49 ∧
    8 * nthD LibEtaL11Hecke60.cs 49 = 5 * nthD sq60 50 - 12 * sigS 50 ∧
    8 * nthD LibEtaL11Hecke60.cs 50 = 5 * nthD sq60 51 - 12 * sigS 51 ∧
    8 * nthD LibEtaL11Hecke60.cs 51 = 5 * nthD sq60 52 - 12 * sigS 52 ∧
    8 * nthD LibEtaL11Hecke60.cs 52 = 5 * nthD sq60 53 - 12 * sigS 53 ∧
    8 * nthD LibEtaL11Hecke60.cs 53 = 5 * nthD sq60 54 - 12 * sigS 54 ∧
    8 * nthD LibEtaL11Hecke60.cs 54 = 5 * nthD sq60 55 - 12 * sigS 55 ∧
    8 * nthD LibEtaL11Hecke60.cs 55 = 5 * nthD sq60 56 - 12 * sigS 56 ∧
    8 * nthD LibEtaL11Hecke60.cs 56 = 5 * nthD sq60 57 - 12 * sigS 57 ∧
    8 * nthD LibEtaL11Hecke60.cs 57 = 5 * nthD sq60 58 - 12 * sigS 58 ∧
    8 * nthD LibEtaL11Hecke60.cs 58 = 5 * nthD sq60 59 - 12 * sigS 59) = true := by decide +kernel

end LibTheta11Sq

#print axioms LibTheta11Sq.th60_head
#print axioms LibTheta11Sq.theta_sq60
