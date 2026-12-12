/-
  lib/WeierPtsZ.lean — T46 shared library (G2076, for agent1 G4 (b2)): affine point counts of a Weierstrass curve
  y² + a₁xy + a₃y = x³ + a₂x² + a₄x + a₆ modulo p on integers, evaluated by the kernel, and the trace a_p = p − #E_aff(𝔽_p).

    wv a x y        the Weierstrass polynomial value at integers x, y
    cntRow / cnt    #{(x, y) ∈ [0,p)² : wv a x y ≡ 0 (mod p)}   (Int.emod; counts by Nat recursion)
    trace a p       p − cnt a p   (= p + 1 − #E(𝔽_p) with the point at infinity)
    curve11a        a = (0, −1, 1, −10, −20)  (the curve 11a, conductor 11)
    traces11a       traces at the primes 2, 3, 5, 7, 13: −2, −1, 1, −2, 4  (decide +kernel)
  Lean 4 core only, no axioms.
-/

namespace LibWeierPtsZ

structure W where
  a1 : Int
  a2 : Int
  a3 : Int
  a4 : Int
  a6 : Int

def wv (a : W) (x y : Int) : Int :=
  y * y + a.a1 * x * y + a.a3 * y - (x * x * x + a.a2 * x * x + a.a4 * x + a.a6)

def hit (a : W) (p : Nat) (x y : Int) : Nat := if wv a x y % (p : Int) = 0 then 1 else 0

/-- #{y < n : p ∣ wv a x y} -/
def cntRow (a : W) (p : Nat) (x : Int) : Nat → Nat
  | 0 => 0
  | n + 1 => cntRow a p x n + hit a p x n

/-- #{(x, y) : x < n, y < p, p ∣ wv a x y} -/
def cntUp (a : W) (p : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => cntUp a p n + cntRow a p n p

def cnt (a : W) (p : Nat) : Nat := cntUp a p p

def trace (a : W) (p : Nat) : Int := (p : Int) - (cnt a p : Int)

def curve11a : W := ⟨0, -1, 1, -10, -20⟩

theorem traces11a : decide (trace curve11a 2 = -2 ∧ trace curve11a 3 = -1 ∧ trace curve11a 5 = 1 ∧
    trace curve11a 7 = -2 ∧ trace curve11a 13 = 4) = true := by decide +kernel

end LibWeierPtsZ

#print axioms LibWeierPtsZ.traces11a
