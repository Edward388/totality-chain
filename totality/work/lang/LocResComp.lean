/-
  lang/LocResComp — LGL Shimura step, piece E2 (the restriction maps of lang/LocRes form a presheaf). On numerators,
  restriction R_f → R_(fg) is x ↦ x g^n (for the denominator f^n), so
      restricting along g = 1 is the identity:                 x · 1^n = x                       (res_id)
      restricting along g then h is restricting along g h:     (x g^n) h^n = x (g h)^n           (res_comp)
  and the denominators match: ((f g) h)^n = (f (g h))^n (den_assoc). Together with lang/LocRes.res_wd these are the
  presheaf axioms for the structure sheaf on basic opens.
    one_pow, res_id, res_comp, den_assoc
  Lean 4 core plus lang/LocRes; proofs by hand (lib_ring), no axioms.
-/
import lang.LocRes

namespace LocResComp

open DetChain LibRing FrobTrace2 FrobBase

section
variable {R : Type} (K : CRing R)

theorem one_pow : ∀ n, powR K K.one n = K.one
  | 0 => rfl
  | n + 1 => by
    show K.mul K.one (powR K K.one n) = K.one
    rw [one_pow n]
    lib_ring

/-- **restriction along 1 is the identity.** -/
theorem res_id (x : R) (n : Nat) : K.mul x (powR K K.one n) = x := by
  rw [one_pow K n]
  lib_ring

/-- **restriction along g then h is restriction along g h.** -/
theorem res_comp (g h x : R) (n : Nat) :
    K.mul (K.mul x (powR K g n)) (powR K h n) = K.mul x (powR K (K.mul g h) n) := by
  rw [pow_mulB K g h n]
  lib_ring

theorem den_assoc (f g h : R) (n : Nat) :
    powR K (K.mul (K.mul f g) h) n = powR K (K.mul f (K.mul g h)) n := by
  have e : K.mul (K.mul f g) h = K.mul f (K.mul g h) := by lib_ring
  rw [e]

end

end LocResComp

#print axioms LocResComp.one_pow
#print axioms LocResComp.res_id
#print axioms LocResComp.res_comp
#print axioms LocResComp.den_assoc
