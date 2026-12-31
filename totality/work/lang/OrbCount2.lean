/-
  lang/OrbCount2 — LGL Shimura step E11 (point counts as orbital integrals), first case: for GL_2-conjugacy classes
  over F_p the number of 2 × 2 matrices with trace t and determinant d is
      #{M ∈ M_2(F_p) : tr M = t, det M = d} = p^2 + p · χ(t^2 − 4 d),   χ = the Legendre symbol (χ(0) = 0),
  i.e. #M + p = p^2 + p · #{y : y^2 = t^2 − 4 d}. The count is the size of the fibre of the characteristic-polynomial
  map (the orbital volume times the class size). Checked here by computation for every t, d at p = 3 and p = 5
  (cnt, sqc, okAll; check3, check5 by rfl on Boolean evaluation).
    cnt, sqc, okTD, okAll, check3, check5
  Lean 4 core only; proofs by rfl (concrete numeric computation), no axioms.
-/

namespace OrbCount2

/-- sum of f i over i < n (structural recursion). -/
def sumN (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumN f n + f n

/-- 1 if the Boolean holds, else 0. -/
def ind (b : Bool) : Nat := cond b 1 0

/-- the number of matrices (a b; c e) over F_p with a + e = t and a e − b c = d (mod p). -/
def cnt (p t d : Nat) : Nat :=
  sumN (fun a => sumN (fun b => sumN (fun c => sumN (fun e =>
    ind (Nat.beq ((a + e) % p) t && Nat.beq ((a * e + p * p - b * c) % p) d)) p) p) p) p

/-- the number of square roots of x mod p. -/
def sqc (p x : Nat) : Nat := sumN (fun y => ind (Nat.beq ((y * y) % p) x)) p

/-- the identity #M + p = p^2 + p · #{y : y^2 = t^2 − 4 d} at one pair (t, d). -/
def okTD (p t d : Nat) : Bool := Nat.beq (cnt p t d + p) (p * p + p * sqc p ((t * t + 4 * p - 4 * d) % p))

/-- the identity for every t, d < p. -/
def okAll (p : Nat) : Bool :=
  Nat.beq (sumN (fun t => sumN (fun d => ind (okTD p t d)) p) p) (p * p)

/-- **p = 3: the count formula holds for all 9 pairs (t, d).** -/
theorem check3 : okAll 3 = true := rfl

/-- **p = 5: the count formula holds for all 25 pairs (t, d).** -/
theorem check5 : okAll 5 = true := rfl

end OrbCount2

#print axioms OrbCount2.check3
#print axioms OrbCount2.check5
