/-
  hodge/ModHand.lean — T41 cycle 239 (goal G4, step 1): the Nat.mod lemmas needed for balanced characters, proved
  by hand from the axiom-free unfoldings Nat.mod.eq_def, Nat.modCore.eq_def, Nat.modCore.go.eq_def (core's own
  Nat.mod_eq_of_lt, Nat.add_mod_right, … depend on propext).

  Lean 4 core only.
    go_fuel      the fuel of Nat.modCore.go is irrelevant (any fuel > x)
    go_lt        x < y ⇒ go … x = x
    go_le        y ≤ x ⇒ go … (F + 1) x = go … F (x − y)
    mod_go       x % y = go y _ (x + 1) x _
    mod_lt'      x < y ⇒ x % y = x
    add_sub'     (x + y) − y = x
    add_mod'     (x + y) % y = x % y
    add_mul_mod' (x + b·y) % y = x % y
-/
namespace ModHand

theorem go_fuel (y : Nat) (hy : 0 < y) : ∀ (F F' x : Nat) (h : x < F) (h' : x < F'),
    Nat.modCore.go y hy F x h = Nat.modCore.go y hy F' x h'
  | 0, _, x, h, _ => absurd h (Nat.not_lt_zero x)
  | _, 0, x, _, h' => absurd h' (Nat.not_lt_zero x)
  | F + 1, F' + 1, x, h, h' => by
    rw [Nat.modCore.go.eq_def, Nat.modCore.go.eq_def]
    show (if hyx : y ≤ x then Nat.modCore.go y hy F (x - y) _ else x)
      = (if hyx : y ≤ x then Nat.modCore.go y hy F' (x - y) _ else x)
    by_cases hyx : y ≤ x
    · rw [dite_eq_left hyx, dite_eq_left hyx]; exact go_fuel y hy F F' (x - y) _ _
    · rw [dite_eq_right hyx, dite_eq_right hyx]

theorem go_lt (y : Nat) (hy : 0 < y) : ∀ (F x : Nat) (h : x < F), x < y → Nat.modCore.go y hy F x h = x
  | 0, x, h, _ => absurd h (Nat.not_lt_zero x)
  | F + 1, x, h, hxy => by
    rw [Nat.modCore.go.eq_def]
    show (if hyx : y ≤ x then Nat.modCore.go y hy F (x - y) _ else x) = x
    rw [dite_eq_right (Nat.not_le_of_gt hxy)]

theorem go_le (y : Nat) (hy : 0 < y) (F x : Nat) (h : x < F + 1) (hyx : y ≤ x) (h2 : x - y < F) :
    Nat.modCore.go y hy (F + 1) x h = Nat.modCore.go y hy F (x - y) h2 := by
  rw [Nat.modCore.go.eq_def]
  show (if hyx : y ≤ x then Nat.modCore.go y hy F (x - y) _ else x) = _
  rw [dite_eq_left hyx]

theorem go_arg (y : Nat) (hy : 0 < y) (F x x' : Nat) (h : x < F) (h' : x' < F) (e : x = x') :
    Nat.modCore.go y hy F x h = Nat.modCore.go y hy F x' h' := by
  subst e; rfl

theorem mod_go (y : Nat) (hy : 0 < y) : ∀ x, x % y = Nat.modCore.go y hy (x + 1) x (Nat.lt_succ_self x)
  | 0 => by
    show Nat.mod 0 y = _
    rw [Nat.mod.eq_def]
    exact (go_lt y hy 1 0 _ hy).symm
  | k + 1 => by
    show Nat.mod (k + 1) y = _
    rw [Nat.mod.eq_def]
    show (if y ≤ k + 1 then Nat.modCore (k + 1) y else k + 1) = _
    by_cases hyx : y ≤ k + 1
    · rw [ite_eq_left hyx, Nat.modCore.eq_def, dite_eq_left hy]
    · rw [ite_eq_right hyx]
      exact (go_lt y hy (k + 2) (k + 1) _ (Nat.gt_of_not_le hyx)).symm

theorem mod_lt' (x y : Nat) (hxy : x < y) : x % y = x := by
  have hy : 0 < y := Nat.lt_of_le_of_lt (Nat.zero_le x) hxy
  rw [mod_go y hy x]
  exact go_lt y hy (x + 1) x _ hxy

theorem add_sub' (x : Nat) : ∀ y, (x + y) - y = x
  | 0 => rfl
  | y + 1 => by
    show (x + y + 1) - (y + 1) = x
    rw [Nat.succ_sub_succ]; exact add_sub' x y

theorem add_mod' (x y : Nat) (hy : 0 < y) : (x + y) % y = x % y := by
  rw [mod_go y hy (x + y), mod_go y hy x]
  have hle : y ≤ x + y := Nat.le_add_left y x
  have h2 : (x + y) - y < x + y := by rw [add_sub' x y]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self x) (Nat.succ_le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self x) (Nat.succ_le_of_lt (Nat.lt_add_of_pos_right hy))))
  rw [go_le y hy (x + y) (x + y) _ hle h2]
  have e : (x + y) - y = x := add_sub' x y
  -- rewrite the argument and adjust the fuel
  rw [go_fuel y hy (x + y) (x + 1) ((x + y) - y) h2 (by rw [e]; exact Nat.lt_succ_self x)]
  exact go_arg y hy (x + 1) _ _ _ _ e

theorem add_mul_mod' (x y : Nat) (hy : 0 < y) : ∀ b, (x + b * y) % y = x % y
  | 0 => by rw [Nat.zero_mul, Nat.add_zero]
  | b + 1 => by
    rw [Nat.succ_mul, ← Nat.add_assoc, add_mod' _ y hy]
    exact add_mul_mod' x y hy b

end ModHand

#print axioms ModHand.go_fuel
#print axioms ModHand.go_lt
#print axioms ModHand.go_le
#print axioms ModHand.go_arg
#print axioms ModHand.mod_go
#print axioms ModHand.mod_lt'
#print axioms ModHand.add_sub'
#print axioms ModHand.add_mod'
#print axioms ModHand.add_mul_mod'
