/-
  lang/SuperSingN — LGL Shimura step, piece E9 (traces of a supersingular Frobenius). If the trace is a = 0 (the
  supersingular case over F_p, p ≥ 5), then s_(n+2) = −q s_n, so
      s_(2m+1) = 0,   s_(2m) = 2 (−q)^m                                     (odd_zero, even_val)
  and the counts are N_(2m+1) = 1 + q^(2m+1), N_(2m) = 1 + q^(2m) − 2 (−q)^m             (count_odd, count_even)
  e.g. #E(F_(p^2)) = (p + 1)^2 for a supersingular E over F_p.
    step, odd_zero, even_val, count_odd, count_even
  Lean 4 core plus lang/FrobTrace2 and lib/Semi (lib_nat); proofs by hand (lib_ring), no axioms.
-/
import lang.FrobTrace2
import lib.Semi

namespace SuperSingN

open DetChain LibRing FrobTrace2

section
variable {R : Type} (K : CRing R)

theorem step (q : R) (n : Nat) : sN K K.zero q (n + 2) = K.neg (K.mul q (sN K K.zero q n)) := by
  show K.add (K.mul K.zero (sN K K.zero q (n + 1))) (K.neg (K.mul q (sN K K.zero q n))) = K.neg (K.mul q (sN K K.zero q n))
  lib_ring

/-- **odd traces vanish.** -/
theorem odd_zero (q : R) : ∀ m, sN K K.zero q (m + m + 1) = K.zero
  | 0 => rfl
  | m + 1 => by
    have e : m + 1 + (m + 1) + 1 = (m + m + 1) + 2 := by lib_nat
    rw [e, step K q (m + m + 1), odd_zero q m]
    lib_ring

/-- **even traces: s_(2m) = 2 (−q)^m.** -/
theorem even_val (q : R) : ∀ m, sN K K.zero q (m + m) = K.mul (K.add K.one K.one) (powR K (K.neg q) m)
  | 0 => by
    show K.add K.one K.one = K.mul (K.add K.one K.one) K.one
    lib_ring
  | m + 1 => by
    have e : m + 1 + (m + 1) = (m + m) + 2 := by lib_nat
    rw [e, step K q (m + m), even_val q m]
    show K.neg (K.mul q (K.mul (K.add K.one K.one) (powR K (K.neg q) m)))
      = K.mul (K.add K.one K.one) (K.mul (K.neg q) (powR K (K.neg q) m))
    lib_ring

theorem count_odd (q : R) (m : Nat) :
    K.add (K.add K.one (powR K q (m + m + 1))) (K.neg (sN K K.zero q (m + m + 1))) = K.add K.one (powR K q (m + m + 1)) := by
  rw [odd_zero K q m]
  lib_ring

theorem count_even (q : R) (m : Nat) :
    K.add (K.add K.one (powR K q (m + m))) (K.neg (sN K K.zero q (m + m)))
      = K.add (K.add K.one (powR K q (m + m))) (K.neg (K.mul (K.add K.one K.one) (powR K (K.neg q) m))) := by
  rw [even_val K q m]

end

end SuperSingN

#print axioms SuperSingN.step
#print axioms SuperSingN.odd_zero
#print axioms SuperSingN.even_val
#print axioms SuperSingN.count_odd
#print axioms SuperSingN.count_even
