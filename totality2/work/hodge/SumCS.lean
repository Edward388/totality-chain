/-
  hodge/SumCS.lean — HC-T3d tool: the Cauchy-Schwarz inequality for finite sums of rationals,
  n * sum_{i<n} f_i^2 - (sum_{i<n} f_i)^2 >= 0, by the exact identity
  sum_{i<n} (f_i - a)^2 = T - 2 a S + n a^2 (S = sum f_i, T = sum f_i^2) and induction on n.
    sq_dev   the deviation identity
    sum_cs   the Cauchy-Schwarz inequality
  Lean 4 core plus ns/AcuteSum. Proofs by hand.
-/
import ns.AcuteSum

namespace SumCS
open LibRat LibRing AcuteSum

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **The deviation identity: sum (f_i - a)^2 = T - 2 a S + n a^2.** -/
theorem sq_dev (f : Nat → Q) (a : Q) : ∀ n,
    sumQ (fun i => M (A (f i) (N a)) (A (f i) (N a))) n
      = A (A (sumQ (fun i => M (f i) (f i)) n) (N (M (A a a) (sumQ f n)))) (M (castN ratR n) (M a a))
  | 0 => by
    show ratR.zero = A (A ratR.zero (N (M (A a a) ratR.zero))) (M ratR.zero (M a a))
    lib_ring
  | k + 1 => by
    show A (sumQ (fun i => M (A (f i) (N a)) (A (f i) (N a))) k) (M (A (f k) (N a)) (A (f k) (N a)))
      = A (A (A (sumQ (fun i => M (f i) (f i)) k) (M (f k) (f k))) (N (M (A a a) (A (sumQ f k) (f k)))))
          (M (A ratR.one (castN ratR k)) (M a a))
    rw [sq_dev f a k]
    generalize sumQ (fun i => M (f i) (f i)) k = T
    generalize sumQ f k = S
    generalize castN ratR k = c
    lib_ring

/-- **Cauchy-Schwarz: n * sum f_i^2 >= (sum f_i)^2.** -/
theorem sum_cs (f : Nat → Q) : ∀ n,
    ratPos.nn (A (M (castN ratR n) (sumQ (fun i => M (f i) (f i)) n)) (N (M (sumQ f n) (sumQ f n))))
  | 0 => by
    show ratPos.nn (A (M ratR.zero ratR.zero) (N (M ratR.zero ratR.zero)))
    have e : A (M ratR.zero ratR.zero) (N (M ratR.zero ratR.zero)) = ratR.zero := by lib_ring
    rw [e]
    exact ratPos.nn_zero
  | k + 1 => by
    have ih := sum_cs f k
    have dv := sq_dev f (f k) k
    have hd : ratPos.nn (sumQ (fun i => M (A (f i) (N (f k))) (A (f i) (N (f k)))) k) :=
      sum_nn _ k (fun i _ => ratPos.nn_sq _)
    rw [dv] at hd
    show ratPos.nn (A (M (A ratR.one (castN ratR k)) (A (sumQ (fun i => M (f i) (f i)) k) (M (f k) (f k))))
      (N (M (A (sumQ f k) (f k)) (A (sumQ f k) (f k)))))
    revert ih hd
    generalize sumQ (fun i => M (f i) (f i)) k = T
    generalize sumQ f k = S
    generalize castN ratR k = c
    intro ih hd
    have e : A (M (A ratR.one c) (A T (M (f k) (f k)))) (N (M (A S (f k)) (A S (f k))))
        = A (A (M c T) (N (M S S))) (A (A T (N (M (A (f k) (f k)) S))) (M c (M (f k) (f k)))) := by lib_ring
    rw [e]
    exact ratPos.nn_add _ _ ih hd

end SumCS

#print axioms SumCS.sq_dev
#print axioms SumCS.sum_cs
