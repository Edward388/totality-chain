/-
  hodge/BalAppend.lean — T41 cycle 704 (goal G417): balanced lists form a cancellative monoid under ⊔, every m.

  Lean 4 core plus hodge/HalfIff (all_and), hodge/HalfGeneral (all_imp, beq_self), lib/Semi (lib_nat).
    tsum_app     T_t(A ++ B) = T_t(A) + T_t(B)
    len_app      |A ++ B| = |A| + |B|
    bal_append   A, B balanced ⇒ A ++ B balanced
    bal_cancel   A balanced, A ++ B balanced ⇒ B balanced
  So a Hodge character with a balanced sub-list A splits as A ⊔ B with B Hodge: reduction along any
  balanced block (pairs, m/2, longer blocks) is exact, in both directions.
-/
import hodge.HalfIff

namespace BalAppend
open Indecomp HalfGeneral HalfIff

theorem tsum_app (m t : Nat) : ∀ A B : List Nat, tsum m t (A ++ B) = tsum m t A + tsum m t B
  | [], B => (Nat.zero_add _).symm
  | a :: A, B => by
    show (t * a) % m + tsum m t (A ++ B) = ((t * a) % m + tsum m t A) + tsum m t B
    rw [tsum_app m t A B, Nat.add_assoc]

theorem len_app {α : Type} : ∀ A B : List α, (A ++ B).length = A.length + B.length
  | [], B => (Nat.zero_add _).symm
  | _ :: A, B => by
    show (A ++ B).length + 1 = (A.length + 1) + B.length
    rw [len_app A B]; lib_nat

theorem add_cancel (k : Nat) : ∀ x y : Nat, k + x = k + y → x = y := by
  induction k with
  | zero => intro x y h; rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | succ k ih =>
    intro x y h
    apply ih
    have h' : (k + x) + 1 = (k + y) + 1 := by
      have e1 : k + 1 + x = (k + x) + 1 := by lib_nat
      have e2 : k + 1 + y = (k + y) + 1 := by lib_nat
      rw [← e1, ← e2]; exact h
    exact Nat.succ.inj h'

theorem bal_append (m : Nat) (A B : List Nat) (ha : bal m A = true) (hb : bal m B = true) :
    bal m (A ++ B) = true := by
  unfold bal at ha hb ⊢
  have both := all_and _ _ _ ha hb
  apply all_imp _ _ _ _ both
  intro t hboth
  have h2 : (Nat.beq (tsum m t A + tsum m t A) (A.length * m)
      && Nat.beq (tsum m t B + tsum m t B) (B.length * m)) = true := hboth
  cases a : Nat.beq (tsum m t A + tsum m t A) (A.length * m) with
  | false => rw [a] at h2; exact Bool.noConfusion h2
  | true =>
    rw [a] at h2
    have e1 := Nat.eq_of_beq_eq_true a
    have e2 := Nat.eq_of_beq_eq_true h2
    show Nat.beq (tsum m t (A ++ B) + tsum m t (A ++ B)) ((A ++ B).length * m) = true
    rw [tsum_app, len_app]
    have e3 : tsum m t A + tsum m t B + (tsum m t A + tsum m t B)
        = (tsum m t A + tsum m t A) + (tsum m t B + tsum m t B) := by lib_nat
    have e4 : (A.length + B.length) * m = A.length * m + B.length * m := by lib_nat
    rw [e3, e4, e1, e2]
    exact beq_self _

theorem bal_cancel (m : Nat) (A B : List Nat) (ha : bal m A = true) (hab : bal m (A ++ B) = true) :
    bal m B = true := by
  unfold bal at ha hab ⊢
  have both := all_and _ _ _ ha hab
  apply all_imp _ _ _ _ both
  intro t hboth
  have h2 : (Nat.beq (tsum m t A + tsum m t A) (A.length * m)
      && Nat.beq (tsum m t (A ++ B) + tsum m t (A ++ B)) ((A ++ B).length * m)) = true := hboth
  cases a : Nat.beq (tsum m t A + tsum m t A) (A.length * m) with
  | false => rw [a] at h2; exact Bool.noConfusion h2
  | true =>
    rw [a] at h2
    have e1 := Nat.eq_of_beq_eq_true a
    have e2 := Nat.eq_of_beq_eq_true h2
    rw [tsum_app, len_app] at e2
    have e3 : tsum m t A + tsum m t B + (tsum m t A + tsum m t B)
        = (tsum m t A + tsum m t A) + (tsum m t B + tsum m t B) := by lib_nat
    have e4 : (A.length + B.length) * m = A.length * m + B.length * m := by lib_nat
    rw [e3, e4, e1] at e2
    rw [add_cancel _ _ _ e2]
    exact beq_self _

end BalAppend

#print axioms BalAppend.tsum_app
#print axioms BalAppend.len_app
#print axioms BalAppend.add_cancel
#print axioms BalAppend.bal_append
#print axioms BalAppend.bal_cancel
