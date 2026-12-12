/-
  ym/MatTrace — T45, G35b-2 (steps D2c, D2e): the trace T_n(A) = Σ_{k ≤ n} Mat(A)_{kk} is cyclic,
  T(A∘B) = T(B∘A), and conjugation invariant: Q∘P = I ⇒ T((P∘A)∘Q) = T(A). Integral domain with n + 1 distinct points.
  Lean 4 core only, no axioms.
-/
import ym.MatId

namespace MatTrace

open DetChain LibRing LibSum Homog HomogId MatId

variable {R : Type} (K : CRing R)

def T (A : M2 R) (n : Nat) : R := sum (toSemi K) (fun k => Mat K A n k k) (rng (n + 1))

theorem comp_assoc (A B C : M2 R) : comp K (comp K A B) C = comp K A (comp K B C) := by
  unfold comp; dsimp only; congr 1 <;> lib_ring

theorem comp_I (A : M2 R) : comp K (I2 K) A = A := by
  unfold comp I2; dsimp only
  cases A with
  | mk p1 q1 p2 q2 => dsimp only; congr 1 <;> lib_ring

theorem T_comp (n : Nat) (pts : List R) (hI : IdThm K n pts) (A B : M2 R) :
    T K (comp K A B) n = sum (toSemi K) (fun k => sum (toSemi K) (fun j => K.mul (Mat K A n j k) (Mat K B n k j))
      (rng (n + 1))) (rng (n + 1)) := by
  unfold T
  apply sum_ext_mem; intro k hk
  exact mat_comp K n pts hI A B k (LibBinom.mem_rng hk) k (LibBinom.mem_rng hk)

/-- **cyclicity** -/
theorem T_cyc (n : Nat) (pts : List R) (hI : IdThm K n pts) (A B : M2 R) :
    T K (comp K A B) n = T K (comp K B A) n := by
  rw [T_comp K n pts hI, T_comp K n pts hI, sum_swap (toSemi K)]
  apply sum_ext; intro k; apply sum_ext; intro j
  show K.mul _ _ = K.mul _ _; rw [K.mul_comm]

/-- **conjugation invariance** -/
theorem T_conj (n : Nat) (pts : List R) (hI : IdThm K n pts)
    (A P Q : M2 R) (hQP : comp K Q P = I2 K) : T K (comp K (comp K P A) Q) n = T K A n := by
  rw [T_cyc K n pts hI, ← comp_assoc, hQP, comp_I]

end MatTrace

#print axioms MatTrace.comp_assoc
#print axioms MatTrace.T_cyc
#print axioms MatTrace.T_conj
