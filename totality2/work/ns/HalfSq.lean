/-
  ns/HalfSq.lean — T37 goal NS-CN1c-9e4j (3g) (the grouped squares are the plain sum): the sum ssq H c of
  ns/HalfNorm, grouped by modes (four coefficients each), equals sum_{i < nb H} c_i^2, and so
  gsum H c >= 2 sum_{i < nb H} c_i^2.
    add4        i + 4 = 4 + i (by induction, no library lemma)
    sum_front   sum_{i < n+1} f i = f 0 + sum_{i < n} f (i+1)
    sum_front4  sum_{i < 4+m} f i = (f 0 + f 1) + (f 2 + f 3) + sum_{i < m} f (4+i)
    ssq_eq      ssq H c = sum_{i < nb H} c_i^2
    gram_ge     gsum H c >= 2 sum_{i < nb H} c_i^2
  Lean 4 core plus ns/HalfNorm, ns/AcuteP. Proofs by hand.
-/
import ns.HalfNorm
import ns.AcuteP

namespace HalfSq
open LibRat LibRing GalerkinQ CrossBasis HalfGram HalfNorm AcuteSum

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem add4 : ∀ i : Nat, i + 4 = 4 + i
  | 0 => rfl
  | i + 1 => congrArg Nat.succ (add4 i)

theorem sum_front (f : Nat → Q) : ∀ n, sumQ f (n + 1) = A (f 0) (sumQ (fun i => f (i + 1)) n)
  | 0 => by
    show A ratR.zero (f 0) = A (f 0) ratR.zero
    lib_ring
  | n + 1 => by
    show A (sumQ f (n + 1)) (f (n + 1)) = A (f 0) (A (sumQ (fun i => f (i + 1)) n) (f (n + 1)))
    rw [sum_front f n]
    generalize sumQ (fun i => f (i + 1)) n = S
    lib_ring

theorem sum_front4 (f : Nat → Q) (m : Nat) :
    sumQ f (4 + m) = A (A (A (f 0) (f 1)) (A (f 2) (f 3))) (sumQ (fun i => f (4 + i)) m) := by
  rw [← add4 m]
  show sumQ f ((m + 3) + 1) = _
  rw [sum_front f (m + 3)]
  show A (f 0) (sumQ (fun i => f (i + 1)) ((m + 2) + 1)) = _
  rw [sum_front (fun i => f (i + 1)) (m + 2)]
  show A (f 0) (A (f 1) (sumQ (fun i => f (i + 1 + 1)) ((m + 1) + 1))) = _
  rw [sum_front (fun i => f (i + 1 + 1)) (m + 1)]
  show A (f 0) (A (f 1) (A (f 2) (sumQ (fun i => f (i + 1 + 1 + 1)) (m + 1)))) = _
  rw [sum_front (fun i => f (i + 1 + 1 + 1)) m]
  have e : sumQ (fun i => f (i + 1 + 1 + 1 + 1)) m = sumQ (fun i => f (4 + i)) m :=
    AcuteP.sum_congr' _ _ m (fun i _ => congrArg f (add4 i))
  show A (f 0) (A (f 1) (A (f 2) (A (f 3) (sumQ (fun i => f (i + 1 + 1 + 1 + 1)) m)))) = _
  rw [e]
  generalize sumQ (fun i => f (4 + i)) m = S
  lib_ring

/-- **The grouped squares are the plain sum of squares.** -/
theorem ssq_eq : ∀ (H : List K3) (c : Nat → Q), ssq H c = sumQ (fun i => M (c i) (c i)) (nb H)
  | [], _ => rfl
  | _ :: t, c => by
    show A (s4 c) (ssq t (fun i => c (4 + i))) = sumQ (fun i => M (c i) (c i)) (4 + nb t)
    rw [sum_front4, ssq_eq t (fun i => c (4 + i))]
    all_goals rfl

/-- **The Gram sum is at least twice the sum of the squares of the coefficients.** -/
theorem gram_ge (R : Nat) (H : List K3) (hb : ∀ h, h ∈ H → inBox R h = true) (c : Nat → Q) :
    ratPos.nn (A (gsum H c) (N (A (sumQ (fun i => M (c i) (c i)) (nb H)) (sumQ (fun i => M (c i) (c i)) (nb H))))) := by
  rw [← ssq_eq H c]
  exact gsum_ge R H hb c

end HalfSq

#print axioms HalfSq.add4
#print axioms HalfSq.sum_front
#print axioms HalfSq.sum_front4
#print axioms HalfSq.ssq_eq
#print axioms HalfSq.gram_ge
