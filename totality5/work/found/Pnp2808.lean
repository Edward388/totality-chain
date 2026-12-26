/-
  T330 piece 2808. found/Pnp2808 -- W53s attack (d), step d-4: a moving gate has a nonzero coefficient.
  For i < n the all-ones sum is the e_i sum plus the coefficient at i (lsum_eI). So if a period-6 gate takes
  different values on 1^n and on e_i, its coefficient at i is not 0 mod 6 (moves_coef). Together with half2_moves /
  half3_moves (Pnp2804): every unit-zero input rejected by a half sits in the support (mod 6) of some gate.
    * lsum_eI, moves_coef.
  CIC dependence: none.
-/
import found.Pnp2807
namespace Found.Pnp2808
set_option autoImplicit false
open LibMod (md dv)
open Found.Pnp2578 (lsum)
open Found.Pnp2579 (Gate gval)

theorem lsum_eI (a : Nat -> Nat) (i : Nat) : forall n, i < n -> lsum a (fun _ => true) n = lsum a (Found.Pnp2802.eI i) n + a i
  | 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h => by
    show lsum a (fun _ => true) n + a n = lsum a (Found.Pnp2802.eI i) n + cond (!(Nat.beq n i)) (a n) 0 + a i
    cases Found.Pnp2558.le_cases i n (Nat.le_of_lt_succ h) with
    | inl e =>
      subst e
      rw [LibMod.beq_self]
      show lsum a (fun _ => true) i + a i = lsum a (Found.Pnp2802.eI i) i + 0 + a i
      rw [Nat.add_zero, Found.Pnp2770.lsum_congr a (fun _ => true) (Found.Pnp2802.eI i) i (fun j hj => by
        show true = !(Nat.beq j i)
        cases e : Nat.beq j i with
        | false => rfl
        | true => exact absurd (LibMod.beq_true e) (Nat.ne_of_lt hj))]
    | inr hl =>
      have hb : Nat.beq n i = false := by
        cases e : Nat.beq n i with
        | false => rfl
        | true => exact absurd (LibMod.beq_true e) (Nat.ne_of_gt hl)
      rw [hb, lsum_eI a i n hl]
      show lsum a (Found.Pnp2802.eI i) n + a i + a n = lsum a (Found.Pnp2802.eI i) n + a n + a i
      rw [Nat.add_right_comm]

/-- **A gate that moves between 1^n and e_i has a coefficient at i that is not 0 mod 6.** -/
theorem moves_coef (n : Nat) (g : Gate) (hp : forall v, g.2 (v + 6) = g.2 v) (i : Nat) (hi : i < n)
    (hm : gval n g (fun _ => true) ≠ gval n g (Found.Pnp2802.eI i)) : md 6 (g.1 i) ≠ 0 := fun h0 => hm (by
  show g.2 (lsum g.1 (fun _ => true) n) = g.2 (lsum g.1 (Found.Pnp2802.eI i) n)
  rw [lsum_eI g.1 i n hi]
  have e : g.1 i = md 6 (g.1 i) + 6 * dv 6 (g.1 i) := by rw [Nat.add_comm]; exact LibMod.spec 6 (g.1 i)
  rw [h0, Nat.zero_add] at e
  rw [e]
  exact Found.Pnp2661.per_mulk 6 g.2 hp _ _)

end Found.Pnp2808

#print axioms Found.Pnp2808.lsum_eI
#print axioms Found.Pnp2808.moves_coef
