/-
  lang/OrbCount7 — LGL Shimura step E11 (point counts as orbital integrals), continued from lang/OrbCount2:
  (1) the count formula #{M : tr M = t, det M = d} + p = p^2 + p · #{y : y^2 = t^2 − 4 d} at p = 7 for all (t, d);
  (2) the fibre count of the product map used in the general argument:
      #{(b, c) ∈ F_p^2 : b c = k} = p − 1 for k ≠ 0 and 2 p − 1 for k = 0,  at p = 3, 5, 7          (bc3, bc5, bc7)
  (with #{a : a (t − a) = d} = #{y : y^2 = t^2 − 4 d} this gives the formula for every odd p: the remaining general step).
    bcc, okBC, check7, bc3, bc5, bc7
  Lean 4 core plus lang/OrbCount2; proofs by rfl (concrete numeric computation), no axioms.
-/
import lang.OrbCount2

namespace OrbCount7

open OrbCount2

/-- #{(b, c) : b c = k mod p}. -/
def bcc (p k : Nat) : Nat := sumN (fun b => sumN (fun c => ind (Nat.beq ((b * c) % p) k)) p) p

/-- the product fibre counts p − 1 (k ≠ 0) and 2 p − 1 (k = 0) for every k < p, written without subtraction. -/
def okBC (p : Nat) : Bool :=
  Nat.beq (bcc p 0 + 1) (2 * p) &&
  Nat.beq (sumN (fun k => ind (Nat.beq (bcc p (k + 1) + 1) p)) (p - 1)) (p - 1)

set_option maxHeartbeats 0 in
/-- **p = 7: the count formula holds for all 49 pairs (t, d).** -/
theorem check7 : okAll 7 = true := rfl

/-- **p = 3: product fibre counts.** -/
theorem bc3 : okBC 3 = true := rfl

/-- **p = 5: product fibre counts.** -/
theorem bc5 : okBC 5 = true := rfl

/-- **p = 7: product fibre counts.** -/
theorem bc7 : okBC 7 = true := rfl

end OrbCount7

#print axioms OrbCount7.check7
#print axioms OrbCount7.bc3
#print axioms OrbCount7.bc5
#print axioms OrbCount7.bc7
