/-
  hodge/CornerLen.lean — HODGE goal HC-T3d (counting tool): the corner list of the Riemann sums of
  stmt/hodgef/Simplex has at most (n + 1)^d entries, so a Riemann sum at grid size n is a sum of at most (n + 1)^d
  terms, each with weight (1/n)^d.
    len_app, len_map, len_filter    hand length lemmas for append, map, filter
    len_loop, len_range             the length of List.range
    len_fold                        a fold that appends lists of length at most B
    corners_len                     the statement
  Lean 4 core plus stmt/hodgef/Simplex. Proofs by hand.
-/
import stmt.hodgef.Simplex

namespace CornerLen
open Open.HodgeF

theorem len_app {α : Type} : ∀ l1 l2 : List α, (l1 ++ l2).length = l1.length + l2.length
  | [], l2 => (Nat.zero_add _).symm
  | a :: l1, l2 => by
    show (l1 ++ l2).length + 1 = (l1.length + 1) + l2.length
    rw [len_app l1 l2, Nat.add_assoc, Nat.add_comm l2.length 1, ← Nat.add_assoc]

theorem len_map {α β : Type} (f : α → β) : ∀ l : List α, (l.map f).length = l.length
  | [] => rfl
  | a :: l => by
    show (l.map f).length + 1 = l.length + 1
    rw [len_map f l]

theorem len_filter {α : Type} (p : α → Bool) : ∀ l : List α, (l.filter p).length ≤ l.length
  | [] => Nat.le_refl 0
  | a :: l => by
    unfold List.filter
    cases p a with
    | true => exact Nat.succ_le_succ (len_filter p l)
    | false => exact Nat.le_succ_of_le (len_filter p l)

theorem len_loop : ∀ (m : Nat) (l : List Nat), (List.range.loop m l).length = m + l.length
  | 0, l => (Nat.zero_add _).symm
  | m + 1, l => by
    show (List.range.loop m (m :: l)).length = m + 1 + l.length
    rw [len_loop m (m :: l)]
    show m + (l.length + 1) = m + 1 + l.length
    rw [Nat.add_comm l.length 1, Nat.add_assoc]

theorem len_range (n : Nat) : (List.range n).length = n := len_loop n []

theorem len_fold {β : Type} (F : Nat → List β) (B : Nat) (hF : ∀ i, (F i).length ≤ B) :
    ∀ (l : List Nat) (acc : List β),
      (l.foldl (fun acc i => acc ++ F i) acc).length ≤ acc.length + B * l.length
  | [], acc => Nat.le_refl _
  | i :: l, acc => by
    show (l.foldl (fun acc i => acc ++ F i) (acc ++ F i)).length ≤ acc.length + (B * l.length + B)
    have h1 := len_fold F B hF l (acc ++ F i)
    rw [len_app] at h1
    have h2 : acc.length + (F i).length + B * l.length ≤ acc.length + B + B * l.length :=
      Nat.add_le_add_right (Nat.add_le_add_left (hF i) _) _
    have e : acc.length + B + B * l.length = acc.length + (B * l.length + B) := by
      rw [Nat.add_assoc, Nat.add_comm B]
    exact Nat.le_trans h1 (e ▸ h2)

/-- **There are at most (n + 1)^d corners.** -/
theorem corners_len : ∀ d n : Nat, (corners d n).length ≤ (n + 1) ^ d
  | 0, _ => Nat.le_refl 1
  | d + 1, n => by
    show ((List.range (n + 1)).foldl (fun acc i =>
      acc ++ ((corners d n).filter (fun c => decide (i + sumN c + d + 1 ≤ n))).map (fun c => i :: c)) []).length
        ≤ (n + 1) ^ d * (n + 1)
    have h := len_fold (fun i => ((corners d n).filter (fun c => decide (i + sumN c + d + 1 ≤ n))).map
      (fun c => i :: c)) (corners d n).length
      (fun i => by
        show (((corners d n).filter _).map _).length ≤ _
        rw [len_map]
        exact len_filter _ _) (List.range (n + 1)) []
    rw [len_range] at h
    have h0 : ([] : List (List Nat)).length + (corners d n).length * (n + 1) = (corners d n).length * (n + 1) :=
      Nat.zero_add _
    rw [h0] at h
    exact Nat.le_trans h (Nat.mul_le_mul (corners_len d n) (Nat.le_refl _))

end CornerLen

#print axioms CornerLen.len_app
#print axioms CornerLen.len_map
#print axioms CornerLen.len_filter
#print axioms CornerLen.len_loop
#print axioms CornerLen.len_range
#print axioms CornerLen.len_fold
#print axioms CornerLen.corners_len
