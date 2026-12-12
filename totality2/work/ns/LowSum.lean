/-
  ns/LowSum.lean — T37 cycle 842 (goal G552): the weighted sum of LowStep, in the form of LowAssemble's (ii), over
  any ordered ring (ℚ included): if 0 ≤ x_n, 4x_n ≤ 1, w_n ≥ 0 and a'_n − a_n = −x_n(a'_n + a_n) + h N_n for n < N,
    8·D ≤ 2·G' + 2·G + 16·q,
  D = Σ w x (a' − a)²,  G' = Σ w x a'²,  G = Σ w x a²,  q = Σ w x (hN)².

  Lean 4 core plus ns/LowStep (low_pt), ns/LowAssemble (m2, m8), ns/DyadicLarge (sum_le), lib/RingTac.
-/
import ns.LowStep
import ns.LowAssemble

namespace LowSum
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge LowStep LowAssemble

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)
include O

omit O in
theorem m2_sum (f : Nat → R) : ∀ M, sumN K (fun n => m2 K (f n)) M = m2 K (sumN K f M)
  | 0 => by show K.zero = K.add K.zero K.zero; lib_ring
  | M + 1 => by
    show K.add (sumN K (fun n => m2 K (f n)) M) (m2 K (f M)) = m2 K (K.add (sumN K f M) (f M))
    rw [m2_sum f M]; unfold m2; lib_ring

omit O in
theorem m8_sum (f : Nat → R) (M : Nat) : sumN K (fun n => m8 K (f n)) M = m8 K (sumN K f M) := by
  unfold m8 m4
  rw [m2_sum K (fun n => m2 K (m2 K (f n))), m2_sum K (fun n => m2 K (f n)), m2_sum]

theorem low_sum (w x a a' Nn : Nat → R) (h : R) (N : Nat) (hw : ∀ n, O.nn (w n)) (hx : ∀ n, O.nn (x n))
    (h4 : ∀ n, Le K O.toCone (K.add (K.add (x n) (x n)) (K.add (x n) (x n))) K.one)
    (st : ∀ n, K.add (a' n) (K.neg (a n)) = K.add (K.neg (K.mul (x n) (K.add (a' n) (a n)))) (K.mul h (Nn n))) :
    Le K O.toCone (m8 K (sumN K (fun n => K.mul (w n) (K.mul (x n) (K.mul (K.add (a' n) (K.neg (a n))) (K.add (a' n) (K.neg (a n)))))) N))
      (K.add (K.add (m2 K (sumN K (fun n => K.mul (w n) (K.mul (x n) (K.mul (a' n) (a' n)))) N))
          (m2 K (sumN K (fun n => K.mul (w n) (K.mul (x n) (K.mul (a n) (a n)))) N)))
        (m8 K (m2 K (sumN K (fun n => K.mul (w n) (K.mul (x n) (K.mul (K.mul h (Nn n)) (K.mul h (Nn n))))) N)))) := by
  have pt : ∀ n, Le K O.toCone (m8 K (K.mul (w n) (K.mul (x n) (K.mul (K.add (a' n) (K.neg (a n))) (K.add (a' n) (K.neg (a n)))))))
      (K.add (K.add (m2 K (K.mul (w n) (K.mul (x n) (K.mul (a' n) (a' n))))) (m2 K (K.mul (w n) (K.mul (x n) (K.mul (a n) (a n))))))
        (m8 K (m2 K (K.mul (w n) (K.mul (x n) (K.mul (K.mul h (Nn n)) (K.mul h (Nn n)))))))) := by
    intro n
    have l := le_mul_nn K O.toCone (w n) _ _ (hw n) (low_pt K O (a n) (a' n) (x n) (K.mul h (Nn n)) (hx n) (h4 n) (st n))
    cases l with
    | intro d hd =>
      refine ⟨d, hd.1, ?_⟩
      have e1 : K.add (m8 K (K.mul (w n) (K.mul (x n) (K.mul (K.add (a' n) (K.neg (a n))) (K.add (a' n) (K.neg (a n))))))) d
          = K.add (K.mul (w n) (e8 K (K.mul (x n) (K.mul (K.add (a' n) (K.neg (a n))) (K.add (a' n) (K.neg (a n))))))) d := by
        unfold m8 m4 m2 e8; lib_ring
      rw [e1, hd.2]; unfold m8 m4 m2 e8; lib_ring
  have sm := sum_le K O.toCone _ _ pt N
  have L : sumN K (fun n => m8 K (K.mul (w n) (K.mul (x n) (K.mul (K.add (a' n) (K.neg (a n))) (K.add (a' n) (K.neg (a n))))))) N
      = m8 K (sumN K (fun n => K.mul (w n) (K.mul (x n) (K.mul (K.add (a' n) (K.neg (a n))) (K.add (a' n) (K.neg (a n)))))) N) := by
    exact m8_sum K _ N
  have Rr : sumN K (fun n => K.add (K.add (m2 K (K.mul (w n) (K.mul (x n) (K.mul (a' n) (a' n))))) (m2 K (K.mul (w n) (K.mul (x n) (K.mul (a n) (a n))))))
        (m8 K (m2 K (K.mul (w n) (K.mul (x n) (K.mul (K.mul h (Nn n)) (K.mul h (Nn n)))))))) N
      = K.add (K.add (m2 K (sumN K (fun n => K.mul (w n) (K.mul (x n) (K.mul (a' n) (a' n)))) N))
          (m2 K (sumN K (fun n => K.mul (w n) (K.mul (x n) (K.mul (a n) (a n)))) N)))
        (m8 K (m2 K (sumN K (fun n => K.mul (w n) (K.mul (x n) (K.mul (K.mul h (Nn n)) (K.mul h (Nn n))))) N))) := by
    rw [sumN_add, sumN_add, m2_sum K (fun n => K.mul (w n) (K.mul (x n) (K.mul (a' n) (a' n)))),
      m2_sum K (fun n => K.mul (w n) (K.mul (x n) (K.mul (a n) (a n)))),
      m8_sum K (fun n => m2 K (K.mul (w n) (K.mul (x n) (K.mul (K.mul h (Nn n)) (K.mul h (Nn n)))))),
      m2_sum K (fun n => K.mul (w n) (K.mul (x n) (K.mul (K.mul h (Nn n)) (K.mul h (Nn n)))))]
  rw [L, Rr] at sm; exact sm

end Gen

end LowSum

#print axioms LowSum.m2_sum
#print axioms LowSum.m8_sum
#print axioms LowSum.low_sum
