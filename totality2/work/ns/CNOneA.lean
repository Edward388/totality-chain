/-
  ns/CNOneA.lean — T37 goal NS-CN1c-9e4j (3o) (sums for the parameter choice): the neighbour constant of
  ns/GridPq.Lq is h times a constant Cq that does not depend on h, each Cq (q < n) is at most Cmax = sum of the Cq
  when all are nonnegative, and a constant sum is n times the term.
    cq, lq_eq       Lq = h Cq
    cq_nn           Cq >= 0 for nonnegative bounds
    term_le         each term of a nonnegative sum is at most the sum (Cq <= Cmax)
    sum_const       sum of n copies of x = n x
  Lean 4 core plus ns/GridPq, ns/AcuteP. Proofs by hand.
-/
import ns.GridPq
import ns.AcuteP

namespace CNOneA
open LibRat LibRing AcuteSum AcuteP BdLip

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- The constant with Lq = h Cq. -/
def cq (m : Nat) (B : Nat → Nat → Q) (Bl : Nat → Q) (ρ : Q) : Q :=
  A (sumQ (fun i => sumQ (fun j => A (M (B i j) ρ) (M (B i j) ρ)) m) m) (sumQ (fun i => Bl i) m)

/-- **Lq = h Cq.** -/
theorem lq_eq (m : Nat) (B : Nat → Nat → Q) (Bl : Nat → Q) (h ρ : Q) :
    GridPq.Lq m B Bl h ρ = M h (cq m B Bl ρ) := by
  show A (sumQ (fun i => sumQ (fun j => A (M (M (B i j) h) ρ) (M (M (B i j) ρ) h)) m) m) (sumQ (fun i => M (Bl i) h) m)
    = M h (A (sumQ (fun i => sumQ (fun j => A (M (B i j) ρ) (M (B i j) ρ)) m) m) (sumQ (fun i => Bl i) m))
  have e1 : sumQ (fun i => sumQ (fun j => A (M (M (B i j) h) ρ) (M (M (B i j) ρ) h)) m) m
      = M h (sumQ (fun i => sumQ (fun j => A (M (B i j) ρ) (M (B i j) ρ)) m) m) := by
    rw [← sum_scale h _ m]
    refine sum_congr _ _ (fun i => ?_) m
    show sumQ (fun j => A (M (M (B i j) h) ρ) (M (M (B i j) ρ) h)) m
      = M h (sumQ (fun j => A (M (B i j) ρ) (M (B i j) ρ)) m)
    rw [← sum_scale h _ m]
    exact sum_congr _ _ (fun j => by lib_ring) m
  have e2 : sumQ (fun i => M (Bl i) h) m = M h (sumQ (fun i => Bl i) m) := by
    rw [← sum_scale h _ m]
    exact sum_congr _ _ (fun i => by lib_ring) m
  rw [e1, e2]
  lib_ring

/-- **Cq >= 0.** -/
theorem cq_nn (m : Nat) (B : Nat → Nat → Q) (Bl : Nat → Q) (ρ : Q) (hρ : ratPos.nn ρ)
    (hB : ∀ i j, ratPos.nn (B i j)) (hBl : ∀ i, ratPos.nn (Bl i)) : ratPos.nn (cq m B Bl ρ) :=
  ratPos.nn_add _ _
    (sum_nn _ m (fun i _ => sum_nn _ m (fun j _ =>
      ratPos.nn_add _ _ (ratPos.nn_mul _ _ (hB i j) hρ) (ratPos.nn_mul _ _ (hB i j) hρ))))
    (sum_nn _ m (fun i _ => hBl i))

/-- **Each term of a nonnegative sum is at most the sum.** -/
theorem term_le (f : Nat → Q) (n : Nat) (hf : ∀ i, i < n → ratPos.nn (f i)) (j : Nat) (hj : j < n) :
    ratPos.nn (A (sumQ f n) (N (f j))) := by
  have e : A (f j) (N (f j)) = ratR.zero := by lib_ring
  exact sum_ge_one f (f j) n hf j hj (by rw [e]; exact ratPos.nn_zero)

/-- **A constant sum.** -/
theorem sum_const (x : Q) : ∀ n, sumQ (fun _ => x) n = M (castN ratR n) x
  | 0 => by
    show ratR.zero = M ratR.zero x
    lib_ring
  | k + 1 => by
    show A (sumQ (fun _ => x) k) x = M (A ratR.one (castN ratR k)) x
    rw [sum_const x k]
    lib_ring

end CNOneA

#print axioms CNOneA.cq
#print axioms CNOneA.lq_eq
#print axioms CNOneA.cq_nn
#print axioms CNOneA.term_le
#print axioms CNOneA.sum_const
