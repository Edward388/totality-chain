/-
  hodge/UpCase.lean — HODGE goal HC-T1c-e4c (onto, upper case assembled): let z = (z₀, z₁) be close to the fixed
  vector g = (a, b) from N₀ on (4|z(n) − g|² ≤ e²|z(n)|², hodge/UpPick), a ≠ 0, and w = b/a with |w₁| + |w₂| ≤ 1.
  Then an upper simplex s and t ∈ Δ² of the octahedral triangulation have σ_s(t) = [1 : w] (hodge/OctUpHit) and
  the lines of z and σ_s(t) make an angle ≤ e (hodge/AngScale.up_lim).
    ginv, ginv_mul    1/a = conj(a)/|a|² in ℚ(i), (1/a)·a = 1
    up_case           the onto clause in the upper case
  Lean 4 core plus hodge/OctUpHit, hodge/AngScale. Proofs by hand.
-/
import hodge.OctUpHit
import hodge.AngScale

namespace UpCase
open Open.HodgeF LibRat Open.RQ P1Oct P1OctMap P1OctBox AngleW AngScale OctUpHit

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg
local notation "T2" => A ratR.one ratR.one

/-- 1/a = conj(a)/|a|². -/
def ginv (a : GQ) : GQ := (M (invQ (gnorm2 a)) a.1, M (invQ (gnorm2 a)) (N a.2))

theorem ginv_mul (a : GQ) (ha : gnorm2 a ≠ zeroQ) : gmul (ginv a) a = (oneQ, zeroQ) := by
  have h := mul_invQ _ ha
  apply pext
  · show A (M (M (invQ (gnorm2 a)) a.1) a.1) (N (M (M (invQ (gnorm2 a)) (N a.2)) a.2)) = oneQ
    have e : A (M (M (invQ (gnorm2 a)) a.1) a.1) (N (M (M (invQ (gnorm2 a)) (N a.2)) a.2))
        = M (A (M a.1 a.1) (M a.2 a.2)) (invQ (gnorm2 a)) := by
      generalize invQ (gnorm2 a) = v
      generalize a.1 = x
      generalize a.2 = y
      lib_ring
    rw [e]
    exact h
  · show A (M (M (invQ (gnorm2 a)) a.1) a.2) (M (M (invQ (gnorm2 a)) (N a.2)) a.1) = ratR.zero
    generalize invQ (gnorm2 a) = v
    generalize a.1 = x
    generalize a.2 = y
    lib_ring

/-- **The onto clause in the upper case.** -/
theorem up_case (z0 z1 : CR) (a b : GQ) (e : Q) (he : ratPos.nn e) (ha : gnorm2 a ≠ zeroQ) (N0 : Nat)
    (H : ∀ n, N0 ≤ n → ratPos.nn (A (M (M e e) (A (A ratR.zero (gnorm2 (z0 n))) (gnorm2 (z1 n))))
      (N (M (A T2 T2) (A (gnorm2 (gsub (z0 n) a)) (gnorm2 (gsub (z1 n) b)))))))
    (h1 : ratPos.nn (A ratR.one (N (A (gmul (ginv a) b).1 (gmul (ginv a) b).2))))
    (h2 : ratPos.nn (A ratR.one (N (A (N (gmul (ginv a) b).1) (gmul (ginv a) b).2))))
    (h3 : ratPos.nn (A ratR.one (A (gmul (ginv a) b).1 (gmul (ginv a) b).2)))
    (h4 : ratPos.nn (A ratR.one (N (A (gmul (ginv a) b).1 (N (gmul (ginv a) b).2))))) :
    ∃ s t, s ∈ octK ∧ InSimplex (octSig s).d t ∧ AngleLe [z0, z1] ((octSig s).map t) e := by
  obtain ⟨s, t, hs, ht, hm⟩ := up_hit (gmul (ginv a) b) h1 h2 h3 h4
  refine ⟨s, t, hs, ht, ?_⟩
  show AngleLe [z0, z1] (sigMap s t) e
  rw [hm]
  exact up_lim z0 z1 a b (ginv a) e he (ginv_mul a ha) N0 H

end UpCase

#print axioms UpCase.ginv
#print axioms UpCase.ginv_mul
#print axioms UpCase.up_case
