/-
  T330 piece 3463. found/Pnp3463 -- H67 route (i), near-linear decider, step (c4g-14c-8f-2a): the structural log of a power.
  The structural half hv (Pnp2290) halves a double exactly (hv_dbl). So the structural halving count lgF k (Pnp2290)
  of 2^j is j for every fuel k >= j (lgF_pow), and lg (2^j) = j (lg_pow). Both instance classes of the gap problem
  (yesG, NEx) ask |T| = 2^(lg |T|) with the division log of Pnp2507; for such T the structural log of |T| is that same
  exponent (lg_tab). So the decider may compute the point length by structural halvings only, with no Nat.div lemma.
    * hv_dbl, lgF_pow, lg_pow, lg_tab.
  CIC dependence: none.
-/
import found.Pnp2290
import found.Pnp2549
import found.Pnp3048
import lib.Semi
namespace Found.Pnp3463
set_option autoImplicit false
open Found.Pnp2290 (hv lgF lg)

/-- **the structural half of a double.** -/
theorem hv_dbl : forall a : Nat, hv (a + a) = a
  | 0 => rfl
  | a + 1 => by
    have e : (a + 1) + (a + 1) = (a + a) + 2 := by lib_nat
    rw [e]
    show hv (a + a) + 1 = a + 1
    rw [hv_dbl a]

theorem pow_pos1 : forall j : Nat, 1 <= 2 ^ j
  | 0 => Nat.le_refl 1
  | j + 1 => by
    rw [← Found.Pnp3048.two_pow]
    exact Nat.le_trans (pow_pos1 j) (Nat.le_add_right _ _)

theorem ble_pow (j : Nat) : Nat.ble (2 ^ (j + 1)) 1 = false := by
  rw [← Found.Pnp3048.two_pow]
  have h : 2 <= 2 ^ j + 2 ^ j := Nat.add_le_add (pow_pos1 j) (pow_pos1 j)
  match hb : Nat.ble (2 ^ j + 2 ^ j) 1 with
  | false => rfl
  | true =>
    have h1 : 2 ^ j + 2 ^ j <= 1 := Nat.le_of_ble_eq_true hb
    exact absurd (Nat.le_trans h h1) (Nat.not_succ_le_self 1)

/-- **the structural halving count of 2^j.** -/
theorem lgF_pow : forall (j k : Nat), j <= k -> lgF k (2 ^ j) = j
  | 0, 0, _ => rfl
  | 0, _ + 1, _ => rfl
  | j + 1, 0, h => absurd h (Nat.not_succ_le_zero j)
  | j + 1, k + 1, h => by
    show (match Nat.ble (2 ^ (j + 1)) 1 with
      | true => 0
      | false => lgF k (hv (2 ^ (j + 1))) + 1) = j + 1
    rw [ble_pow j, ← Found.Pnp3048.two_pow, hv_dbl]
    show lgF k (2 ^ j) + 1 = j + 1
    rw [lgF_pow j k (Nat.le_of_succ_le_succ h)]

/-- **the structural log of 2^j.** -/
theorem lg_pow (j : Nat) : lg (2 ^ j) = j :=
  lgF_pow j (2 ^ j) (Nat.le_of_lt (Found.Pnp2549.lt_pow2 j))

/-- **on gap tables the structural log is the division log.** -/
theorem lg_tab (T : List Bool) (h : T.length = 2 ^ Found.Pnp2507.lg T.length) : lg T.length = Found.Pnp2507.lg T.length := by
  rw [h, lg_pow]
  rw [← h]

end Found.Pnp3463

#print axioms Found.Pnp3463.hv_dbl
#print axioms Found.Pnp3463.pow_pos1
#print axioms Found.Pnp3463.ble_pow
#print axioms Found.Pnp3463.lgF_pow
#print axioms Found.Pnp3463.lg_pow
#print axioms Found.Pnp3463.lg_tab
