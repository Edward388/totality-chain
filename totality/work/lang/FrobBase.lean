/-
  lang/FrobBase — LGL Shimura step, piece E9 (base change of the point count). If α, β are the Weil numbers of a
  genus one curve over F_q (a = α + β, q = α β), then over F_(q^m) the Frobenius is the m-th power, with trace
  s_m(a, q) = α^m + β^m and determinant q^m = α^m β^m, and its trace sequence is the subsequence of multiples of m:
      s_n(s_m(a, q), q^m) = s_(m n)(a, q)                                                  (s_base)
  so the counts satisfy N_n(F_(q^m)) = N_(m n)(F_q) (count_base). Tools: α^(a+b) = α^a α^b (pow_addR),
  (α^m)^n = α^(m n) (pow_powR), (α β)^n = α^n β^n (pow_mulB).
    pow_addR, pow_powR, pow_mulB, s_base, count_base
  Lean 4 core plus lang/FrobWeil; proofs by hand (lib_ring), no axioms.
-/
import lang.FrobWeil

namespace FrobBase

open DetChain LibRing FrobTrace2 FrobWeil

section
variable {R : Type} (K : CRing R)

theorem pow_addR (x : R) (a : Nat) : ∀ b, powR K x (a + b) = K.mul (powR K x a) (powR K x b)
  | 0 => by
    show powR K x a = K.mul (powR K x a) K.one
    lib_ring
  | b + 1 => by
    show K.mul x (powR K x (a + b)) = K.mul (powR K x a) (K.mul x (powR K x b))
    rw [pow_addR x a b]
    lib_ring

theorem pow_powR (x : R) (m : Nat) : ∀ n, powR K (powR K x m) n = powR K x (m * n)
  | 0 => rfl
  | n + 1 => by
    show K.mul (powR K x m) (powR K (powR K x m) n) = powR K x (m * n + m)
    rw [pow_powR x m n, pow_addR K x (m * n) m]
    lib_ring

theorem pow_mulB (α β : R) : ∀ n, powR K (K.mul α β) n = K.mul (powR K α n) (powR K β n)
  | 0 => by
    show K.one = K.mul K.one K.one
    lib_ring
  | n + 1 => by
    show K.mul (K.mul α β) (powR K (K.mul α β) n) = K.mul (K.mul α (powR K α n)) (K.mul β (powR K β n))
    rw [pow_mulB α β n]
    lib_ring

/-- **s_n(s_m(a, q), q^m) = s_(m n)(a, q) for a = α + β, q = α β.** -/
theorem s_base (α β : R) (m n : Nat) :
    sN K (sN K (K.add α β) (K.mul α β) m) (powR K (K.mul α β) m) n = sN K (K.add α β) (K.mul α β) (m * n) := by
  rw [s_weil K α β m, pow_mulB K α β m, s_weil K (powR K α m) (powR K β m) n, pow_powR K α m n, pow_powR K β m n,
    s_weil K α β (m * n)]

/-- **N_n over F_(q^m) equals N_(m n) over F_q.** -/
theorem count_base (α β : R) (m n : Nat) :
    K.add (K.add K.one (powR K (powR K (K.mul α β) m) n))
        (K.neg (sN K (sN K (K.add α β) (K.mul α β) m) (powR K (K.mul α β) m) n))
      = K.add (K.add K.one (powR K (K.mul α β) (m * n))) (K.neg (sN K (K.add α β) (K.mul α β) (m * n))) := by
  rw [s_base K α β m n, pow_powR K (K.mul α β) m n]

end

end FrobBase

#print axioms FrobBase.pow_addR
#print axioms FrobBase.pow_powR
#print axioms FrobBase.pow_mulB
#print axioms FrobBase.s_base
#print axioms FrobBase.count_base
