/-
  bsd/CountGeneral.lean — T39 cycle 5: the point count of y² + y + Q(x) = P(x) at every odd prime
  (hasse_H1 for every curve of this shape: 11a, 37a, 389a, 5077a, …).

  Lean 4 core plus ESChain (cntY, legV, cnt_sq, b2n_beq, ite_iff) and QRChain (rem lemmas).
  Hand proofs.

    affG_eq       #{(x,y) : y² + y + Q(x) ≡ P(x)} = Σ_x #{y : y² + y ≡ C(x)} whenever C(x) + Q(x) ≡ P(x)
    count_general for every odd prime p and all P, Q : ℕ → ℕ:
                  #E(F_p) = 1 + Σ_x (1 + (4(P(x) + (p−1)Q(x)) + 1 | p))
    count_37a, count_389a, count_5077a   the instances
-/
import ESChain

namespace CountGeneral
open FTAChain FrobChain QRChain ESChain

def affG (Q P : Nat → Nat) (p : Nat) : Nat :=
  sumTo p (fun x => sumTo p (fun y => b2n (Nat.beq (rem p (y * y + y + Q x)) (rem p (P x)))))

theorem affG_eq (m' : Nat) (Q P C : Nat → Nat) (hC : ∀ x, rem (m' + 1) (C x + Q x) = rem (m' + 1) (P x)) :
    affG Q P (m' + 1) = sumTo (m' + 1) (fun x => cntY (m' + 1) (C x)) :=
  sum_ext _ _ _ (fun x _ => sum_ext _ _ _ (fun y _ => by
    rw [b2n_beq, b2n_beq]
    apply ite_iff
    rw [← hC x]
    exact ⟨rem_cancel_add m' _ _ (Q x), rem_add_congr m' _ _ (Q x)⟩))

theorem shift_mul (m' P Q : Nat) : rem (m' + 1) ((P + m' * Q) + Q) = rem (m' + 1) P := by
  have e : P + m' * Q + Q = Q * (m' + 1) + P := by
    rw [nadd_assoc, nadd_comm P, nmul_comm m' Q]
    rfl
  rw [e]
  exact rem_add_mul m' P Q

/-- **Point count, every odd prime, every P, Q.** -/
theorem count_general (h : Nat) (hp : Pr (h + h + 1)) (Q P : Nat → Nat) :
    affG Q P (h + h + 1) + 1
      = 1 + sumTo (h + h + 1) (fun x => legV (h + h + 1) (4 * (P x + (h + h) * Q x) + 1)) := by
  rw [affG_eq (h + h) Q P (fun x => P x + (h + h) * Q x) (fun x => shift_mul (h + h) (P x) (Q x)),
    sum_ext _ _ _ (fun x _ => cnt_sq h _ hp)]
  exact nadd_comm _ _

/-- 37a: y² + y + x = x³. -/
theorem count_37a (h : Nat) (hp : Pr (h + h + 1)) :
    affG (fun x => x) (fun x => x * x * x) (h + h + 1) + 1
      = 1 + sumTo (h + h + 1) (fun x => legV (h + h + 1) (4 * (x * x * x + (h + h) * x) + 1)) :=
  count_general h hp _ _

/-- 389a: y² + y + 2x = x³ + x². -/
theorem count_389a (h : Nat) (hp : Pr (h + h + 1)) :
    affG (fun x => 2 * x) (fun x => x * x * x + x * x) (h + h + 1) + 1
      = 1 + sumTo (h + h + 1) (fun x => legV (h + h + 1) (4 * (x * x * x + x * x + (h + h) * (2 * x)) + 1)) :=
  count_general h hp _ _

/-- 5077a: y² + y + 7x = x³ + 6. -/
theorem count_5077a (h : Nat) (hp : Pr (h + h + 1)) :
    affG (fun x => 7 * x) (fun x => x * x * x + 6) (h + h + 1) + 1
      = 1 + sumTo (h + h + 1) (fun x => legV (h + h + 1) (4 * (x * x * x + 6 + (h + h) * (7 * x)) + 1)) :=
  count_general h hp _ _

end CountGeneral

#print axioms CountGeneral.affG_eq
#print axioms CountGeneral.shift_mul
#print axioms CountGeneral.count_general
#print axioms CountGeneral.count_37a
#print axioms CountGeneral.count_389a
#print axioms CountGeneral.count_5077a
