/-
  lang/LucasWeil — LGL Shimura step, piece E9 (the Weil bound over all extensions, algebraic part). With the trace
  sequence s_n = s_n(a, q) of lang/FrobTrace2 (s_n = α^n + β^n) and the companion sequence u_0 = 0, u_1 = 1,
  u_(n+2) = a u_(n+1) − q u_n (u_n = (α^n − β^n)/(α − β)), and D = a² − 4q = (α − β)²:
      s_n² − D u_n² = 4 q^n                                     (lucas_sq)
      s_n s_(n+1) − D u_n u_(n+1) = 2 a q^n                      (lucas_mix)
  So when D ≤ 0 (the Weil bound a² ≤ 4q over F_q) one gets s_n² = 4 q^n + D u_n² ≤ 4 q^n over every F_(q^n): the
  Riemann hypothesis for a genus one curve propagates from F_q to all its extensions.
    uN, step_mix, step_sq, lucas_pair, lucas_sq, lucas_mix
  Lean 4 core plus lang/FrobTrace2; proofs by hand (lib_ring), no axioms.
-/
import lang.FrobTrace2

namespace LucasWeil

open DetChain LibRing FrobTrace2

section
variable {R : Type} (K : CRing R)

/-- u_0 = 0, u_1 = 1, u_(n+2) = a u_(n+1) − q u_n. -/
def uN (a q : R) : Nat → R
  | 0 => K.zero
  | 1 => K.one
  | n + 2 => K.add (K.mul a (uN a q (n + 1))) (K.neg (K.mul q (uN a q n)))

theorem step_mix (a q D S0 S1 U0 U1 : R) :
    K.add (K.mul S1 (K.add (K.mul a S1) (K.neg (K.mul q S0))))
        (K.neg (K.mul D (K.mul U1 (K.add (K.mul a U1) (K.neg (K.mul q U0))))))
      = K.add (K.mul a (K.add (K.mul S1 S1) (K.neg (K.mul D (K.mul U1 U1)))))
          (K.neg (K.mul q (K.add (K.mul S0 S1) (K.neg (K.mul D (K.mul U0 U1)))))) := by
  lib_ring

theorem step_sq (a q D S0 S1 U0 U1 : R) :
    K.add (K.mul (K.add (K.mul a S1) (K.neg (K.mul q S0))) (K.add (K.mul a S1) (K.neg (K.mul q S0))))
        (K.neg (K.mul D (K.mul (K.add (K.mul a U1) (K.neg (K.mul q U0))) (K.add (K.mul a U1) (K.neg (K.mul q U0))))))
      = K.add (K.mul a (K.add (K.mul S1 (K.add (K.mul a S1) (K.neg (K.mul q S0))))
            (K.neg (K.mul D (K.mul U1 (K.add (K.mul a U1) (K.neg (K.mul q U0))))))))
          (K.neg (K.mul q (K.add (K.mul a (K.add (K.mul S0 S1) (K.neg (K.mul D (K.mul U0 U1)))))
            (K.neg (K.mul q (K.add (K.mul S0 S0) (K.neg (K.mul D (K.mul U0 U0))))))))) := by
  lib_ring

theorem lucas_pair (a q D : R) (hD : D = K.add (K.mul a a) (K.neg (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) q))) :
    ∀ n, K.add (K.mul (sN K a q n) (sN K a q n)) (K.neg (K.mul D (K.mul (uN K a q n) (uN K a q n))))
        = K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (powR K q n)
      ∧ K.add (K.mul (sN K a q n) (sN K a q (n + 1))) (K.neg (K.mul D (K.mul (uN K a q n) (uN K a q (n + 1)))))
        = K.mul (K.mul (K.add K.one K.one) a) (powR K q n)
      ∧ K.add (K.mul (sN K a q (n + 1)) (sN K a q (n + 1))) (K.neg (K.mul D (K.mul (uN K a q (n + 1)) (uN K a q (n + 1)))))
        = K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (powR K q (n + 1))
  | 0 => by
    refine ⟨?_, ?_, ?_⟩
    · show K.add (K.mul (K.add K.one K.one) (K.add K.one K.one)) (K.neg (K.mul D (K.mul K.zero K.zero)))
        = K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) K.one
      lib_ring
    · show K.add (K.mul (K.add K.one K.one) a) (K.neg (K.mul D (K.mul K.zero K.one)))
        = K.mul (K.mul (K.add K.one K.one) a) K.one
      lib_ring
    · show K.add (K.mul a a) (K.neg (K.mul D (K.mul K.one K.one)))
        = K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.mul q K.one)
      rw [hD]
      lib_ring
  | n + 1 => by
    obtain ⟨h1, h2, h3⟩ := lucas_pair a q D hD n
    have hp1 : powR K q (n + 1) = K.mul q (powR K q n) := rfl
    have hp2 : powR K q (n + 1 + 1) = K.mul q (K.mul q (powR K q n)) := rfl
    have m2 : K.add (K.mul (sN K a q (n + 1)) (sN K a q (n + 1 + 1))) (K.neg (K.mul D (K.mul (uN K a q (n + 1)) (uN K a q (n + 1 + 1)))))
        = K.mul (K.mul (K.add K.one K.one) a) (powR K q (n + 1)) := by
      have e : K.add (K.mul (sN K a q (n + 1)) (sN K a q (n + 1 + 1))) (K.neg (K.mul D (K.mul (uN K a q (n + 1)) (uN K a q (n + 1 + 1)))))
          = K.add (K.mul a (K.add (K.mul (sN K a q (n + 1)) (sN K a q (n + 1))) (K.neg (K.mul D (K.mul (uN K a q (n + 1)) (uN K a q (n + 1)))))))
              (K.neg (K.mul q (K.add (K.mul (sN K a q n) (sN K a q (n + 1))) (K.neg (K.mul D (K.mul (uN K a q n) (uN K a q (n + 1)))))))) :=
        step_mix K a q D (sN K a q n) (sN K a q (n + 1)) (uN K a q n) (uN K a q (n + 1))
      rw [e, h3, h2, hp1]
      lib_ring
    refine ⟨h3, m2, ?_⟩
    have e : K.add (K.mul (sN K a q (n + 1 + 1)) (sN K a q (n + 1 + 1))) (K.neg (K.mul D (K.mul (uN K a q (n + 1 + 1)) (uN K a q (n + 1 + 1)))))
        = K.add (K.mul a (K.add (K.mul (sN K a q (n + 1)) (sN K a q (n + 1 + 1))) (K.neg (K.mul D (K.mul (uN K a q (n + 1)) (uN K a q (n + 1 + 1)))))))
            (K.neg (K.mul q (K.add (K.mul a (K.add (K.mul (sN K a q n) (sN K a q (n + 1))) (K.neg (K.mul D (K.mul (uN K a q n) (uN K a q (n + 1)))))))
              (K.neg (K.mul q (K.add (K.mul (sN K a q n) (sN K a q n)) (K.neg (K.mul D (K.mul (uN K a q n) (uN K a q n)))))))))) :=
      step_sq K a q D (sN K a q n) (sN K a q (n + 1)) (uN K a q n) (uN K a q (n + 1))
    rw [e, m2, h2, h1, hp2, hp1]
    lib_ring

/-- **s_n² − D u_n² = 4 q^n.** -/
theorem lucas_sq (a q D : R) (hD : D = K.add (K.mul a a) (K.neg (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) q)))
    (n : Nat) : K.add (K.mul (sN K a q n) (sN K a q n)) (K.neg (K.mul D (K.mul (uN K a q n) (uN K a q n))))
      = K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (powR K q n) :=
  (lucas_pair K a q D hD n).1

/-- **s_n s_(n+1) − D u_n u_(n+1) = 2 a q^n.** -/
theorem lucas_mix (a q D : R) (hD : D = K.add (K.mul a a) (K.neg (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) q)))
    (n : Nat) : K.add (K.mul (sN K a q n) (sN K a q (n + 1))) (K.neg (K.mul D (K.mul (uN K a q n) (uN K a q (n + 1)))))
      = K.mul (K.mul (K.add K.one K.one) a) (powR K q n) :=
  (lucas_pair K a q D hD n).2.1

end

end LucasWeil

#print axioms LucasWeil.uN
#print axioms LucasWeil.step_mix
#print axioms LucasWeil.step_sq
#print axioms LucasWeil.lucas_pair
#print axioms LucasWeil.lucas_sq
#print axioms LucasWeil.lucas_mix
