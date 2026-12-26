/-
  lang/FrobModQ — LGL Shimura step, piece E9 (traces modulo q). For s_n = s_n(a, q) of lang/FrobTrace2,
      s_(m+1) = a^(m+1) + q u_m,   u_0 = 0, u_1 = −2, u_(m+2) = a u_(m+1) − a^(m+1) − q u_m       (s_mod)
  so s_n ≡ a^n modulo q for n ≥ 1 and N_n ≡ 1 − a^n modulo q (count_mod): over Z with q = p^r, p divides a iff p
  divides every s_n — ordinary and supersingular reduction are stable under extension of the finite field.
    uM, pair, s_mod, count_mod
  Lean 4 core plus lang/FrobTrace2; proofs by hand (lib_ring), no axioms.
-/
import lang.FrobTrace2

namespace FrobModQ

open DetChain LibRing FrobTrace2

section
variable {R : Type} (K : CRing R)

/-- the quotient (s_(m+1) − a^(m+1)) / q. -/
def uM (a q : R) : Nat → R
  | 0 => K.zero
  | 1 => K.neg (K.add K.one K.one)
  | m + 2 => K.add (K.add (K.mul a (uM a q (m + 1))) (K.neg (powR K a (m + 1)))) (K.neg (K.mul q (uM a q m)))

theorem pair (a q : R) : ∀ m,
    sN K a q (m + 1) = K.add (powR K a (m + 1)) (K.mul q (uM K a q m)) ∧
    sN K a q (m + 2) = K.add (powR K a (m + 2)) (K.mul q (uM K a q (m + 1)))
  | 0 => by
    constructor
    · show a = K.add (K.mul a K.one) (K.mul q K.zero)
      lib_ring
    · show K.add (K.mul a a) (K.neg (K.mul q (K.add K.one K.one)))
        = K.add (K.mul a (K.mul a K.one)) (K.mul q (K.neg (K.add K.one K.one)))
      lib_ring
  | m + 1 => by
    have ih := pair a q m
    refine ⟨ih.2, ?_⟩
    have h3 : sN K a q (m + 3) = K.add (K.mul a (sN K a q (m + 2))) (K.neg (K.mul q (sN K a q (m + 1)))) := rfl
    show sN K a q (m + 3) = K.add (powR K a (m + 3)) (K.mul q (uM K a q (m + 2)))
    rw [h3, ih.1, ih.2]
    show K.add (K.mul a (K.add (powR K a (m + 2)) (K.mul q (uM K a q (m + 1)))))
        (K.neg (K.mul q (K.add (powR K a (m + 1)) (K.mul q (uM K a q m)))))
      = K.add (K.mul a (powR K a (m + 2)))
        (K.mul q (K.add (K.add (K.mul a (uM K a q (m + 1))) (K.neg (powR K a (m + 1)))) (K.neg (K.mul q (uM K a q m)))))
    lib_ring

/-- **s_n ≡ a^n modulo q.** -/
theorem s_mod (a q : R) (m : Nat) : sN K a q (m + 1) = K.add (powR K a (m + 1)) (K.mul q (uM K a q m)) :=
  (pair K a q m).1

/-- **N_n ≡ 1 − a^n modulo q.** -/
theorem count_mod (a q : R) (m : Nat) :
    K.add (K.add K.one (powR K q (m + 1))) (K.neg (sN K a q (m + 1)))
      = K.add (K.add K.one (K.neg (powR K a (m + 1)))) (K.mul q (K.add (powR K q m) (K.neg (uM K a q m)))) := by
  rw [s_mod K a q m]
  show K.add (K.add K.one (K.mul q (powR K q m))) (K.neg (K.add (powR K a (m + 1)) (K.mul q (uM K a q m))))
    = K.add (K.add K.one (K.neg (powR K a (m + 1)))) (K.mul q (K.add (powR K q m) (K.neg (uM K a q m))))
  lib_ring

end

end FrobModQ

#print axioms FrobModQ.uM
#print axioms FrobModQ.pair
#print axioms FrobModQ.s_mod
#print axioms FrobModQ.count_mod
