/-
  ns/AcuteP.lean — T37 goal NS-CN1c-7 (the acute condition of the step from the field): with y = s − λP and λ ≥ 0,
  the plain acute condition 2(P, s) ≥ |s|² − A gives the λ-scaled condition used by ns/GridAcute and ns/GridStep,
  2(s − y, s) − λ|s|² + λA ≥ 0.
    sum_congr'  termwise equal summands give equal sums (no funext)
    sum_scale   Σ c·f i = c·Σ f i
    acute_p     the statement
  Lean 4 core plus ns/AcuteSum. Proofs by hand.
-/
import ns.AcuteSum

namespace AcuteP
open LibRat LibRing AcuteSum

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem sum_congr' (f g : Nat → Q) : ∀ n, (∀ i, i < n → f i = g i) → sumQ f n = sumQ g n
  | 0, _ => rfl
  | k + 1, h => by
    show A (sumQ f k) (f k) = A (sumQ g k) (g k)
    rw [sum_congr' f g k (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem sum_scale (c : Q) (f : Nat → Q) : ∀ n, sumQ (fun i => M c (f i)) n = M c (sumQ f n)
  | 0 => by
    show ratR.zero = M c ratR.zero
    lib_ring
  | k + 1 => by
    show A (sumQ (fun i => M c (f i)) k) (M c (f k)) = M c (A (sumQ f k) (f k))
    rw [sum_scale c f k]
    lib_ring

/-- **The scaled acute condition of the step from the acute condition of the field.** -/
theorem acute_p (m : Nat) (lam Asq : Q) (s y P : Nat → Q) (hlam : ratPos.nn lam)
    (hyd : ∀ i, y i = A (s i) (N (M lam (P i))))
    (hac : ratPos.nn (A (A (A (sumQ (fun i => M (P i) (s i)) m) (sumQ (fun i => M (P i) (s i)) m))
      (N (sumQ (fun i => M (s i) (s i)) m))) Asq)) :
    ratPos.nn (A (A
      (A (sumQ (fun i => M (A (s i) (N (y i))) (s i)) m) (sumQ (fun i => M (A (s i) (N (y i))) (s i)) m))
      (N (M lam (sumQ (fun i => M (s i) (s i)) m)))) (M lam Asq)) := by
  have e1 : sumQ (fun i => M (A (s i) (N (y i))) (s i)) m = sumQ (fun i => M lam (M (P i) (s i))) m :=
    sum_congr' _ _ m (fun i _ => by
      show M (A (s i) (N (y i))) (s i) = M lam (M (P i) (s i))
      rw [hyd i]
      lib_ring)
  have e3 : sumQ (fun i => M lam (M (P i) (s i))) m = M lam (sumQ (fun i => M (P i) (s i)) m) :=
    sum_scale lam (fun i => M (P i) (s i)) m
  rw [e1, e3]
  have e2 : A (A (A (M lam (sumQ (fun i => M (P i) (s i)) m)) (M lam (sumQ (fun i => M (P i) (s i)) m)))
      (N (M lam (sumQ (fun i => M (s i) (s i)) m)))) (M lam Asq)
      = M lam (A (A (A (sumQ (fun i => M (P i) (s i)) m) (sumQ (fun i => M (P i) (s i)) m))
      (N (sumQ (fun i => M (s i) (s i)) m))) Asq) := by lib_ring
  rw [e2]
  exact ratPos.nn_mul _ _ hlam hac

end AcuteP

#print axioms AcuteP.sum_congr'
#print axioms AcuteP.sum_scale
#print axioms AcuteP.acute_p
