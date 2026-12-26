/-
  lang/LocResAdd — LGL Shimura step, piece E2 (restriction is a ring map R_f → R_(fg)). With the sum of fractions
  x/f^n + y/f^m = (x f^m + y f^n)/f^(n+m) (lang/LocRing) and restriction x/f^n ↦ (x g^n)/(f g)^n (lang/LocRes),
  the numerators agree on the nose:
      (x g^n)(f g)^m + (y g^m)(f g)^n = (x f^m + y f^n) g^(n+m)                 (res_add)
  and restriction sends 1/f^0 to 1/(f g)^0 (res_one). With lang/LocRes.res_mul, restriction preserves +, · and 1.
    res_add, res_one
  Lean 4 core plus lang/LocRes; proofs by hand (lib_ring), no axioms.
-/
import lang.LocRes

namespace LocResAdd

open DetChain LibRing FrobTrace2 FrobBase

section
variable {R : Type} (K : CRing R)

/-- **restriction is additive.** -/
theorem res_add (f g x y : R) (n m : Nat) :
    K.add (K.mul (K.mul x (powR K g n)) (powR K (K.mul f g) m)) (K.mul (K.mul y (powR K g m)) (powR K (K.mul f g) n))
      = K.mul (K.add (K.mul x (powR K f m)) (K.mul y (powR K f n))) (powR K g (n + m)) := by
  rw [pow_mulB K f g m, pow_mulB K f g n, pow_addR K g n m]
  lib_ring

/-- **restriction preserves 1.** -/
theorem res_one (g : R) : K.mul K.one (powR K g 0) = K.one := by
  show K.mul K.one K.one = K.one
  lib_ring

end

end LocResAdd

#print axioms LocResAdd.res_add
#print axioms LocResAdd.res_one
