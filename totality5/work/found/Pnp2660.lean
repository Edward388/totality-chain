/-
  T330 piece 2660. found/Pnp2660 -- H67 path (i), piece K6d-11: at most one consistent circuit is left.
  With |R|^l <= 2^t0 and 2 beta + 1 <= 2^l, the bound of Pnp2658.approx_rounds,
      2^t0 Ec^l + 2 beta <= |R|^l + 2 beta 2^t0,
  leaves Ec <= 1 (few_left: Ec >= 2 would give Ec^l >= 2^l and break the bound). So after t0 rounds with the fixed
  seed words at most one circuit of R agrees with f on all chosen points (approx_one); the listing step (OPS Lemma 21,
  Pnp2640.complete_good) then finishes with that single circuit.
    * few_left, small_of, approx_one.
  CIC dependence: none.
-/
import found.Pnp2659
namespace Found.Pnp2660
set_option autoImplicit false
open Found.Pnp9 (pow2)
open Found.Pnp679 (rdW)
open Found.Pnp2591 (wcnt)
open Found.Pnp2512 (NG runN WFC)
open Found.Pnp2603 (GoodR)
open Found.Pnp2641 (Ec)
open Found.Pnp2644 (hitZ)
open Found.Pnp2646 (cntB)
open Found.Pnp2655 (pairsW)
open Found.Pnp2658 (Sx approx_rounds)

theorem few_left (X Rl T beta L : Nat) (hb : 1 ≤ beta) (h : T * X + 2 * beta ≤ Rl + 2 * beta * T) (hR : Rl ≤ T)
    (hl : 2 * beta + 1 ≤ L) (hX : L ≤ X) : False := by
  have a1 : Rl + 2 * beta * T ≤ T + 2 * beta * T := Nat.add_le_add_right hR _
  have e1 : T + 2 * beta * T = T * (2 * beta + 1) := by lib_nat
  have a2 : T * (2 * beta + 1) ≤ T * X := Nat.mul_le_mul_left T (Nat.le_trans hl hX)
  have a3 : T * X + 2 * beta ≤ T * X := Nat.le_trans h (Nat.le_trans a1 (by rw [e1]; exact a2))
  have a4 : 2 * beta + T * X ≤ 0 + T * X := by rw [Nat.add_comm, Nat.zero_add]; exact a3
  have a5 : 2 * beta ≤ 0 := Found.Owf117.cancel_r _ _ _ a4
  have a6 : 2 ≤ 2 * beta := Nat.mul_le_mul_left 2 hb
  exact Nat.not_succ_le_zero 1 (Nat.le_trans a6 a5)

theorem small_of (e Rl T beta l : Nat) (hb : 1 ≤ beta) (hR : Rl ≤ T) (hl : 2 * beta + 1 ≤ 2 ^ l)
    (h : T * e ^ l + 2 * beta ≤ Rl + 2 * beta * T) : e ≤ 1 := by
  cases Found.Pnp2559.lt_or_ge' e 2 with
  | inl hlt => exact Nat.le_of_lt_succ hlt
  | inr hge => exact False.elim (few_left (e ^ l) Rl T beta (2 ^ l) hb h hR hl (Found.Pnp2648.pow_le_l 2 e hge l))

/-- **At most one consistent circuit is left after t0 rounds with fixed seed words.** -/
theorem approx_one (n s k h E : Nat) (R : List (Prod (List NG) Nat)) (hR : forall V, List.Mem V R -> GoodR (n + 1) s V)
    (f : List Bool -> Bool) (pts : List (List Bool)) (hpts : forall y, List.Mem y pts -> y.length = n + 1)
    (hkh : k + 1 = (h + 1) + (h + 1)) (hN : pts.length * 2 ^ k < (E + 1) ^ (h + 1))
    (hno : forall (C : List NG) (o : Nat), WFC (n + 1) 0 C -> o < n + 1 + C.length -> C.length ≤ 3 + k * s + 3 * (h + 1) * k ->
      Exists fun y => List.Mem y pts /\ rdW (runN y C) o ≠ f y)
    (l w c M kk hh t0 : Nat) (hc : 1 ≤ c) (hw : R.length ≤ pow2 w)
    (hkk : kk + 1 = hh + hh) (hNN : (pairsW pts t0).length * 2 ^ kk < pow2 c ^ hh)
    (hM : (R.length ^ l + 1) * pow2 c ≤ pow2 M)
    (hb : 2 * (pow2 c * pow2 c * 2) * E ^ l ≤ (E + 1) ^ l) (y0 : List Bool)
    (hRl : R.length ^ l ≤ 2 ^ t0) (hl : 2 * (pow2 c * pow2 c * 2) + 1 ≤ 2 ^ l) :
    Exists fun g : Nat -> List (List Bool) =>
      Ec f R (Found.Pnp2638.iterP (fun ps => Found.Pnp2636.amin (fun y =>
          pow2 (cntB (fun m => cond (Nat.ble (m + 1) M)
            (Nat.ble hh (wcnt (hitZ m (l * w + 1) (Sx f R l w (ps, y))) (g m))) false) M) * pow2 c) y0 pts) t0 []) ≤ 1 := by
  obtain ⟨g, hg⟩ := approx_rounds n s k h E R hR f pts hpts hkh hN hno l w c M kk hh t0 hc hw hkk hNN hM hb y0
  have hb1 : 1 ≤ pow2 c * pow2 c * 2 :=
    Nat.le_trans (Found.Owf1.pow2_pos c) (Nat.le_trans (Nat.le_mul_of_pos_right _ (Found.Owf1.pow2_pos c))
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos 1)))
  exact ⟨g, small_of _ _ _ _ l hb1 hRl hl hg⟩

end Found.Pnp2660

#print axioms Found.Pnp2660.few_left
#print axioms Found.Pnp2660.small_of
#print axioms Found.Pnp2660.approx_one
