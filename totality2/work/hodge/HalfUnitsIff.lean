/-
  hodge/HalfUnitsIff.lean — T41 cycle 726 (goal G439): balance ⇔ the half-unit test, and the half test in use.

  Lean 4 core plus hodge/HalfUnits (balH, bal_half), hodge/TwistBal (all_fr_elim, all_fr_intro).
    balH_of_bal   bal m c ⇒ balH m c
    bal_iff_balH  entries in (0, m):  bal m c ⇔ balH m c
    ex96          the m = 96 character [1, 25, 49, 73, 46, 94] (APPair2) by the half test (rfl) and bal_half
-/
import hodge.HalfUnits

namespace HalfUnitsIff
open Indecomp HalfGeneral TwistBal HalfUnits

theorem balH_of_bal (m : Nat) (c : List Nat) (hb : bal m c = true) : balH m c = true := by
  unfold bal FermatPrime.units at hb
  unfold balH
  apply all_fr_intro
  intro t ht hp
  have hp' : (Nat.beq (Nat.gcd t m) 1 && Nat.ble (t + t) m) = true := hp
  cases q : Nat.beq (Nat.gcd t m) 1 with
  | false => rw [q] at hp'; exact Bool.noConfusion hp'
  | true => exact all_fr_elim _ _ m hb t ht q

theorem bal_iff_balH (m' : Nat) (c : List Nat) (hc : ∀ x, x ∈ c → 0 < x ∧ x < m' + 1) :
    bal (m' + 1) c = true ↔ balH (m' + 1) c = true :=
  ⟨balH_of_bal _ c, bal_half m' c hc⟩

theorem mem_range (c : List Nat) (m' : Nat) (h : c.all (fun x => Nat.ble 1 x && Nat.ble (x + 1) (m' + 1)) = true) :
    ∀ x, x ∈ c → 0 < x ∧ x < m' + 1 := by
  intro x hx
  induction c with
  | nil => cases hx
  | cons y l ih =>
    have h' : ((Nat.ble 1 y && Nat.ble (y + 1) (m' + 1)) && l.all _) = true := h
    cases a : (Nat.ble 1 y && Nat.ble (y + 1) (m' + 1)) with
    | false => rw [a] at h'; exact Bool.noConfusion h'
    | true =>
      rw [a] at h'
      cases hx with
      | head =>
        cases b : Nat.ble 1 x with
        | false => rw [b] at a; exact Bool.noConfusion a
        | true =>
          rw [b] at a
          exact ⟨Nat.le_of_ble_eq_true b, Nat.le_of_ble_eq_true a⟩
      | tail _ hx' => exact ih h' hx'

theorem ex96 : bal 96 [1, 25, 49, 73, 46, 94] = true :=
  bal_half 95 _ (mem_range _ 95 rfl) rfl

end HalfUnitsIff

#print axioms HalfUnitsIff.balH_of_bal
#print axioms HalfUnitsIff.bal_iff_balH
#print axioms HalfUnitsIff.mem_range
#print axioms HalfUnitsIff.ex96
