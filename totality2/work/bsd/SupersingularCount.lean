/-
  bsd/SupersingularCount.lean — T39 cycle 65: #E(F_p) = p + 1 for y² = x³ + Dx at every prime p ≡ 3 (mod 4).

  Lean 4 core plus bsd/SqCount (sq_count) and bsd/Supersingular2 (sum_leg). Every D (so every CM curve
  y² = x³ − D₀x, D = p − D₀, including the congruent number curves y² = x³ − n²x), every such prime:
    nE_ss        #{(x, y) ∈ F_p² : y² = x³ + Dx} + 1 = p + 1,   i.e.  a_p = 0
  This is the Hasse bound (with equality to p + 1) for infinitely many primes and a whole family, beyond
  the finite checks of BSDChain.hasse_check: a first infinite case of hasse_all_p.
-/
import bsd.SqCount
import bsd.Supersingular2

namespace SupersingularCount
open FTAChain FrobChain QRChain ESChain SqCount Supersingular2

def affSS (p D : Nat) : Nat :=
  sumTo p (fun x => sumTo p (fun y => b2n (Nat.beq (rem p (y * y)) (rem p (x * x * x + D * x)))))

/-- **a_p = 0**: #E(F_p) = p + 1 for y² = x³ + Dx, p ≡ 3 (mod 4) prime. -/
theorem nE_ss (n D : Nat) (hp : Pr ((n + n + 1) + (n + n + 1) + 1)) :
    affSS ((n + n + 1) + (n + n + 1) + 1) D + 1 = ((n + n + 1) + (n + n + 1) + 1) + 1 := by
  let P := (n + n + 1) + (n + n + 1) + 1
  show affSS P D + 1 = P + 1
  have e : affSS P D = sumTo P (fun x => legV P (x * x * x + D * x)) :=
    sum_ext _ _ _ (fun x _ => sq_count (n + n + 1) (x * x * x + D * x) hp)
  rw [e, sum_leg n D hp]

end SupersingularCount

#print axioms SupersingularCount.nE_ss
