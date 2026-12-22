/-
  lang/FrobWeil — LGL Shimura step, piece E9 (Weil numbers): if a = α + β and q = α β (the roots of the Frobenius
  characteristic polynomial x^2 − a x + q), the trace sequence s_n(a, q) of lang/FrobTrace2 is α^n + β^n (s_weil),
  so the Lefschetz counts are N_n = 1 + q^n − α^n − β^n (count_weil): the zeta function of a genus one curve is
  (1 − αT)(1 − βT) / ((1 − T)(1 − qT)) on the level of coefficients. At n = 2: s_2 = a^2 − 2q (s_two).
    s_weil, count_weil, s_two
  Lean 4 core plus lang/FrobTrace2; proofs by hand (lib_ring), no axioms.
-/
import lang.FrobTrace2

namespace FrobWeil

open DetChain LibRing FrobTrace2

section
variable {R : Type} (K : CRing R)

/-- **s_n(α + β, α β) = α^n + β^n.** -/
theorem s_weil (α β : R) : ∀ n, sN K (K.add α β) (K.mul α β) n = K.add (powR K α n) (powR K β n)
  | 0 => rfl
  | 1 => by
    show K.add α β = K.add (K.mul α K.one) (K.mul β K.one)
    lib_ring
  | n + 2 => by
    show K.add (K.mul (K.add α β) (sN K (K.add α β) (K.mul α β) (n + 1)))
        (K.neg (K.mul (K.mul α β) (sN K (K.add α β) (K.mul α β) n)))
      = K.add (K.mul α (K.mul α (powR K α n))) (K.mul β (K.mul β (powR K β n)))
    rw [s_weil α β (n + 1), s_weil α β n]
    show K.add (K.mul (K.add α β) (K.add (K.mul α (powR K α n)) (K.mul β (powR K β n))))
        (K.neg (K.mul (K.mul α β) (K.add (powR K α n) (powR K β n))))
      = K.add (K.mul α (K.mul α (powR K α n))) (K.mul β (K.mul β (powR K β n)))
    lib_ring

/-- **Lefschetz counts in Weil numbers: N_n = 1 + q^n − α^n − β^n.** -/
theorem count_weil (M : M2 R) (α β : R) (ha : tr K M = K.add α β) (hq : det K M = K.mul α β) (N : Nat → R)
    (hN : ∀ n, N n = K.add (K.add K.one (powR K (K.mul α β) n)) (K.neg (tr K (pow2 K M n)))) (n : Nat) :
    N n = K.add (K.add K.one (powR K (K.mul α β) n)) (K.neg (K.add (powR K α n) (powR K β n))) := by
  rw [hN n, tr_pow K M n, ha, hq, s_weil K α β n]

/-- **s_2 = a^2 − 2q.** -/
theorem s_two (a q : R) : sN K a q 2 = K.add (K.mul a a) (K.neg (K.mul (K.add K.one K.one) q)) := by
  show K.add (K.mul a a) (K.neg (K.mul q (K.add K.one K.one))) = _
  lib_ring

end

end FrobWeil

#print axioms FrobWeil.s_weil
#print axioms FrobWeil.count_weil
#print axioms FrobWeil.s_two
