/-
  lib/acc/AccMixSym.lean — T46 shared library, P vs NP cell 5' (round 889, route h1 of W65win). **Mixed-weight gates
  see only the four class counts.** For weights in {0, 1, 2, 4, 5}: two inputs with the same class counts cw 1, cw 2,
  cw 4, cw 5 give the same gate sum (sw_same), hence the same MOD_6 gate value (gate_same); and a gate whose weights
  on a set all equal w is, with the rest fixed, a function of the count on that set alone (one_class: if y and y'
  agree off class w and have the same cw w, the sums agree). This is the symmetry the 0/1 window argument
  (AccGateWin) uses, now per weight class. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMixClass
namespace LibAccMixSym
set_option autoImplicit false
open LibMod (md)
open LibAccMod2Affine (sw)
open LibAccMixClass (cw cf sw_class)

theorem sw_same (a : Nat → Nat) (y y' : Nat → Bool) (n : Nat)
    (hw : ∀ e, e < n → a e = 0 ∨ a e = 1 ∨ a e = 2 ∨ a e = 4 ∨ a e = 5)
    (h1 : cw a y 1 n = cw a y' 1 n) (h2 : cw a y 2 n = cw a y' 2 n)
    (h4 : cw a y 4 n = cw a y' 4 n) (h5 : cw a y 5 n = cw a y' 5 n) : sw a y n = sw a y' n := by
  rw [sw_class a y n hw, sw_class a y' n hw]
  show cw a y 1 n + 2 * cw a y 2 n + 4 * cw a y 4 n + 5 * cw a y 5 n
    = cw a y' 1 n + 2 * cw a y' 2 n + 4 * cw a y' 4 n + 5 * cw a y' 5 n
  rw [h1, h2, h4, h5]

theorem gate_same (h : Nat → Bool) (a : Nat → Nat) (y y' : Nat → Bool) (n : Nat)
    (hw : ∀ e, e < n → a e = 0 ∨ a e = 1 ∨ a e = 2 ∨ a e = 4 ∨ a e = 5)
    (h1 : cw a y 1 n = cw a y' 1 n) (h2 : cw a y 2 n = cw a y' 2 n)
    (h4 : cw a y 4 n = cw a y' 4 n) (h5 : cw a y 5 n = cw a y' 5 n) :
    h (md 6 (sw a y n)) = h (md 6 (sw a y' n)) := by
  rw [sw_same a y y' n hw h1 h2 h4 h5]

/-- Counts of another class agree when y and y' agree off class w. -/
theorem cw_off (a : Nat → Nat) (y y' : Nat → Bool) (w u : Nat) (hu : u ≠ w)
    (hag : ∀ e, a e ≠ w → y e = y' e) : ∀ n, cw a y u n = cw a y' u n
  | 0 => rfl
  | n + 1 => by
    show cw a y u n + cond (y n && Nat.beq (a n) u) 1 0 = cw a y' u n + cond (y' n && Nat.beq (a n) u) 1 0
    rw [cw_off a y y' w u hu hag n]
    cases ha : Nat.beq (a n) u with
    | false => cases y n <;> cases y' n <;> rfl
    | true =>
      have e := Nat.eq_of_beq_eq_true ha
      rw [hag n (fun h' => hu (e.symm.trans h'))]

/-- **one_class.** -/
theorem one_class (a : Nat → Nat) (y y' : Nat → Bool) (n w : Nat)
    (hw : ∀ e, e < n → a e = 0 ∨ a e = 1 ∨ a e = 2 ∨ a e = 4 ∨ a e = 5)
    (hag : ∀ e, a e ≠ w → y e = y' e) (hc : cw a y w n = cw a y' w n) : sw a y n = sw a y' n := by
  have k : ∀ u, cw a y u n = cw a y' u n := fun u =>
    match Nat.decEq u w with
    | isTrue e => by rw [e]; exact hc
    | isFalse ne => cw_off a y y' w u ne hag n
  exact sw_same a y y' n hw (k 1) (k 2) (k 4) (k 5)

end LibAccMixSym

#print axioms LibAccMixSym.sw_same
#print axioms LibAccMixSym.gate_same
#print axioms LibAccMixSym.cw_off
#print axioms LibAccMixSym.one_class
