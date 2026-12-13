/-
  ns/AcuteYoung.lean — T37 goal NS-CN1c-8 (c) (the acute condition of the midpoint field): if
  (P, s) = |s|² − (a, s) + D with D ≥ 0 (the Crank–Nicolson midpoint field: the nonlinear term is orthogonal to s
  and the viscous term gives D), then 2(P, s) ≥ |s|² − |a|², the hypothesis of ns/GridStepA. The proof is
  2(P, s) − |s|² + |a|² = |s − a|² + 2D.
    sum_sq_diff  Σ (s_i − a_i)² = |s|² − 2(a, s) + |a|²
    acute_young  the statement
  Lean 4 core plus ns/AcuteSum. Proofs by hand.
-/
import ns.AcuteSum

namespace AcuteYoung
open LibRat LibRing AcuteSum

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem sum_sq_diff (s a : Nat → Q) : ∀ m,
    sumQ (fun i => M (A (s i) (N (a i))) (A (s i) (N (a i)))) m
      = A (A (sumQ (fun i => M (s i) (s i)) m)
          (N (A (sumQ (fun i => M (a i) (s i)) m) (sumQ (fun i => M (a i) (s i)) m))))
        (sumQ (fun i => M (a i) (a i)) m)
  | 0 => by
    show ratR.zero = A (A ratR.zero (N (A ratR.zero ratR.zero))) ratR.zero
    lib_ring
  | k + 1 => by
    show A (sumQ (fun i => M (A (s i) (N (a i))) (A (s i) (N (a i)))) k) (M (A (s k) (N (a k))) (A (s k) (N (a k))))
      = A (A (A (sumQ (fun i => M (s i) (s i)) k) (M (s k) (s k)))
          (N (A (A (sumQ (fun i => M (a i) (s i)) k) (M (a k) (s k)))
            (A (sumQ (fun i => M (a i) (s i)) k) (M (a k) (s k))))))
        (A (sumQ (fun i => M (a i) (a i)) k) (M (a k) (a k)))
    rw [sum_sq_diff s a k]
    lib_ring

/-- **The acute condition of the midpoint field.** -/
theorem acute_young (m : Nat) (P s a : Nat → Q) (D : Q) (hD : ratPos.nn D)
    (hPs : sumQ (fun i => M (P i) (s i)) m
      = A (A (sumQ (fun i => M (s i) (s i)) m) (N (sumQ (fun i => M (a i) (s i)) m))) D) :
    ratPos.nn (A (A (A (sumQ (fun i => M (P i) (s i)) m) (sumQ (fun i => M (P i) (s i)) m))
      (N (sumQ (fun i => M (s i) (s i)) m))) (sumQ (fun i => M (a i) (a i)) m)) := by
  rw [hPs]
  have hsq : ratPos.nn (sumQ (fun i => M (A (s i) (N (a i))) (A (s i) (N (a i)))) m) :=
    sum_nn _ m (fun i _ => ratPos.nn_sq _)
  rw [sum_sq_diff s a m] at hsq
  generalize sumQ (fun i => M (s i) (s i)) m = SS at hsq ⊢
  generalize sumQ (fun i => M (a i) (s i)) m = AS at hsq ⊢
  generalize sumQ (fun i => M (a i) (a i)) m = AA at hsq ⊢
  have e : A (A (A (A (A SS (N AS)) D) (A (A SS (N AS)) D)) (N SS)) AA
      = A (A (A SS (N (A AS AS))) AA) (A D D) := by lib_ring
  rw [e]
  exact ratPos.nn_add _ _ hsq (ratPos.nn_add _ _ hD hD)

end AcuteYoung

#print axioms AcuteYoung.sum_sq_diff
#print axioms AcuteYoung.acute_young
