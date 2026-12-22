/-
  T330 piece 2636. found/Pnp2636 -- H67 path (i), piece K6a: choosing a point by approximate counts.
  In each round of OPS Theorem 4 (Section 4, original checked) the circuit tries every candidate point y, asks an
  approximate counter A y for the number E y of small circuits still consistent after adding (y, f y), and keeps the
  candidate with the least approximate count. amin finds that candidate by a finite search (amin_mem, amin_le). If the
  counts are q-approximate, (q - 1) E <= q A <= (q + 1) E, then the chosen point loses at most the factor
  (q + 1)/(q - 1) against any candidate y*, in particular against the good point of Lemma 23 (approx_choice):
  (q - 1) E(chosen) <= (q + 1) E(y*).
    * aminA, amin, mem_skip, aminA_mem, aminA_le, amin_mem, amin_le, approx_choice.
  CIC dependence: none.
-/
import found.Pnp2634
namespace Found.Pnp2636
set_option autoImplicit false

/-- Keep the best of b and the list (the earlier one on ties). -/
def aminA {X : Type} (A : X -> Nat) (b : X) : List X -> X
  | [] => b
  | y :: ys => aminA A (cond (Nat.ble (A b) (A y)) b y) ys

/-- The candidate with the least value of A; y0 on the empty list. -/
def amin {X : Type} (A : X -> Nat) (y0 : X) : List X -> X
  | [] => y0
  | y :: ys => aminA A y ys

theorem mem_skip {X : Type} (b y : X) (ys : List X) : forall z, List.Mem z (b :: ys) -> List.Mem z (b :: y :: ys)
  | _, .head _ => .head _
  | _, .tail _ h => .tail _ (.tail _ h)

theorem aminA_mem {X : Type} (A : X -> Nat) : forall (ys : List X) (b : X), List.Mem (aminA A b ys) (b :: ys)
  | [], _ => .head _
  | y :: ys, b => by
    show List.Mem (aminA A (cond (Nat.ble (A b) (A y)) b y) ys) (b :: y :: ys)
    cases Nat.ble (A b) (A y) with
    | true =>
      exact mem_skip b y ys _ (aminA_mem A ys b)
    | false => exact .tail _ (aminA_mem A ys y)

theorem aminA_le {X : Type} (A : X -> Nat) : forall (ys : List X) (b : X),
    A (aminA A b ys) ≤ A b /\ forall y, List.Mem y ys -> A (aminA A b ys) ≤ A y
  | [], _ => ⟨Nat.le_refl _, fun _ h => nomatch h⟩
  | y :: ys, b => by
    show A (aminA A (cond (Nat.ble (A b) (A y)) b y) ys) ≤ A b /\
      forall z, List.Mem z (y :: ys) -> A (aminA A (cond (Nat.ble (A b) (A y)) b y) ys) ≤ A z
    cases h : Nat.ble (A b) (A y) with
    | true =>
      have ih := aminA_le A ys b
      refine ⟨ih.1, fun z hz => ?_⟩
      cases hz with
      | head => exact Nat.le_trans ih.1 (Nat.le_of_ble_eq_true h)
      | tail _ hz => exact ih.2 z hz
    | false =>
      have ih := aminA_le A ys y
      have hl : A y < A b := Found.Pnp2627.ble_false _ _ h
      refine ⟨Nat.le_trans ih.1 (Nat.le_of_lt hl), fun z hz => ?_⟩
      cases hz with
      | head => exact ih.1
      | tail _ hz => exact ih.2 z hz

theorem amin_mem {X : Type} (A : X -> Nat) (y0 : X) : forall ys : List X, ys ≠ [] -> List.Mem (amin A y0 ys) ys
  | [], h => absurd rfl h
  | y :: ys, _ => aminA_mem A ys y

theorem amin_le {X : Type} (A : X -> Nat) (y0 : X) : forall (ys : List X) (y : X), List.Mem y ys -> A (amin A y0 ys) ≤ A y
  | _ :: ys, _, .head _ => (aminA_le A ys _).1
  | _ :: ys, y, .tail _ hy => (aminA_le A ys _).2 y hy

/-- **The least approximate count loses at most (q + 1)/(q - 1) against any candidate.** -/
theorem approx_choice {X : Type} (A E : X -> Nat) (q : Nat) (y0 : X) (ys : List X) (hne : ys ≠ [])
    (hlo : forall y, List.Mem y ys -> (q - 1) * E y ≤ q * A y) (hhi : forall y, List.Mem y ys -> q * A y ≤ (q + 1) * E y)
    (ystar : X) (hs : List.Mem ystar ys) :
    List.Mem (amin A y0 ys) ys /\ (q - 1) * E (amin A y0 ys) ≤ (q + 1) * E ystar := by
  have hm := amin_mem A y0 ys hne
  refine ⟨hm, Nat.le_trans (hlo _ hm) (Nat.le_trans (Nat.mul_le_mul_left q (amin_le A y0 ys ystar hs)) (hhi ystar hs))⟩

end Found.Pnp2636

#print axioms Found.Pnp2636.mem_skip
#print axioms Found.Pnp2636.aminA_mem
#print axioms Found.Pnp2636.aminA_le
#print axioms Found.Pnp2636.amin_mem
#print axioms Found.Pnp2636.amin_le
#print axioms Found.Pnp2636.approx_choice
