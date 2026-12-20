/-
  T330 piece 2098. found/Pnp2098 -- a Bool test for the last-toucher check (route (a)-2, concrete
  checker H10 step (v), part (E1) of PNP_MAP note 91 progress 723): the universal claim checks of the
  certificate are the propositions LCk p n fl u w' (Pnp1286). LCkB p n fl u w' is a Bool test built from
  Nat.ble comparisons and the values of p, and it is true exactly when LCk holds (lckB_sound,
  lckB_comp), so a checker branch that computes LCkB for one index (j, r, e, w') decides the check at
  that index.

  ltB, ltB_t, ltB_of, LCkB, lckB_sound, lckB_comp.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1286

namespace Found.Pnp2098

set_option autoImplicit false

open Found.Pnp1286 (LCk)

/-- a < b as a Bool. -/
def ltB (a b : Nat) : Bool := Nat.ble (a + 1) b

theorem ltB_t {a b : Nat} (h : ltB a b = true) : a < b := Nat.le_of_ble_eq_true h

theorem ltB_of {a b : Nat} (h : a < b) : ltB a b = true := Nat.ble_eq_true_of_le h

/-- The last-toucher check as a Bool. -/
def LCkB (p : Nat -> Bool) (n : Nat) (fl : Bool) (u w' : Nat) : Bool :=
  match fl with
  | true => ltB u n && (p u && (!(ltB u w' && ltB w' n) || !(p w')))
  | false => !(ltB w' n) || !(p w')

theorem lckB_sound (p : Nat -> Bool) (n : Nat) (fl : Bool) (u w' : Nat) (h : LCkB p n fl u w' = true) :
    LCk p n fl u w' := by
  cases fl with
  | false =>
    show w' < n -> p w' = false
    intro hw
    have h' : (!(ltB w' n) || !(p w')) = true := h
    rw [ltB_of hw] at h'
    cases hp : p w' with
    | false => rfl
    | true => rw [hp] at h'; cases h'
  | true =>
    have h' : (ltB u n && (p u && (!(ltB u w' && ltB w' n) || !(p w')))) = true := h
    cases a : ltB u n with
    | false => rw [a] at h'; cases h'
    | true =>
      rw [a] at h'
      cases b : p u with
      | false => rw [b] at h'; cases h'
      | true =>
        rw [b] at h'
        refine ⟨ltB_t a, b, fun h1 h2 => ?_⟩
        rw [ltB_of h1, ltB_of h2] at h'
        cases hp : p w' with
        | false => rfl
        | true => rw [hp] at h'; cases h'

theorem lckB_comp (p : Nat -> Bool) (n : Nat) (fl : Bool) (u w' : Nat) (h : LCk p n fl u w') :
    LCkB p n fl u w' = true := by
  cases fl with
  | false =>
    have h' : w' < n -> p w' = false := h
    show (!(ltB w' n) || !(p w')) = true
    cases c : ltB w' n with
    | false => rfl
    | true => rw [h' (ltB_t c)]; rfl
  | true =>
    have h0 : u < n /\ p u = true /\ (u < w' -> w' < n -> p w' = false) := h
    show (ltB u n && (p u && (!(ltB u w' && ltB w' n) || !(p w')))) = true
    rw [ltB_of h0.1, h0.2.1]
    cases c1 : ltB u w' with
    | false => rfl
    | true =>
      cases c2 : ltB w' n with
      | false => rfl
      | true => rw [h0.2.2 (ltB_t c1) (ltB_t c2)]; rfl

end Found.Pnp2098

#print axioms Found.Pnp2098.ltB_t
#print axioms Found.Pnp2098.ltB_of
#print axioms Found.Pnp2098.lckB_sound
#print axioms Found.Pnp2098.lckB_comp
