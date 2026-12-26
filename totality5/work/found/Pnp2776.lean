/-
  T330 piece 2776. found/Pnp2776 -- W53s attack (b2), step b2-4a: renaming two inputs.
  To free an arbitrary block of inputs (not only the first m, as in Pnp2774) the inputs are renamed by swaps. sumF t n
  is the sum of t k over k < n. Changing t at one place p < n changes the sum by the change at p (sum_upd), and
  swapping the values at two places i, j < n keeps the sum (sum_swap). For a gate (a, h) and an input x, renaming
  both by the swap sw i j keeps the linear form (lsum_sw), hence the gate value and the gate count (cnt_sw); the
  renamed gate list is again period 6, has the same length, and the all-ones input renames to itself.
    * sumF, lsum_sumF, sum_congr, sum_upd, sw, sw_i, sw_j, sw_o, sw_lt, sum_swap, lsum_sw, swG, cnt_sw, per_sw.
  CIC dependence: none.
-/
import found.Pnp2774
namespace Found.Pnp2776
set_option autoImplicit false
open Found.Pnp2579 (Gate gval)
open Found.Pnp2578 (lsum)
open Found.Pnp2589 (cnt)
open Found.Pnp2678 (Per)

def sumF (t : Nat -> Nat) : Nat -> Nat
  | 0 => 0
  | n + 1 => sumF t n + t n

theorem lsum_sumF (a : Nat -> Nat) (x : Nat -> Bool) : forall n, lsum a x n = sumF (fun k => cond (x k) (a k) 0) n
  | 0 => rfl
  | n + 1 => congrArg (· + _) (lsum_sumF a x n)

theorem sum_congr (t u : Nat -> Nat) : forall n, (forall k, k < n -> t k = u k) -> sumF t n = sumF u n
  | 0, _ => rfl
  | n + 1, h => by
    show sumF t n + t n = sumF u n + u n
    rw [sum_congr t u n (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]

theorem ar_u (A B c d e : Nat) (h : A + c = B + d) : A + e + c = B + e + d := by
  rw [Nat.add_right_comm A e c, h, Nat.add_right_comm B d e]

theorem bself : forall k : Nat, Nat.beq k k = true
  | 0 => rfl
  | k + 1 => bself k

theorem lt_ne (p n : Nat) (h : p < n) : p ≠ n := fun e => Nat.lt_irrefl n (e ▸ h)

/-- **Changing one place changes the sum by that change.** -/
theorem sum_upd (t u : Nat -> Nat) (p : Nat) : forall n, p < n -> (forall k, k < n -> k ≠ p -> u k = t k) ->
    sumF u n + t p = sumF t n + u p
  | 0, h, _ => absurd h (Nat.not_lt_zero p)
  | n + 1, h, hu => by
    show sumF u n + u n + t p = sumF t n + t n + u p
    cases Nat.lt_or_ge p n with
    | inl hl =>
      have ih := sum_upd t u p n hl (fun k hk hkp => hu k (Nat.lt_succ_of_lt hk) hkp)
      rw [hu n (Nat.lt_succ_self n) (fun e => lt_ne p n hl e.symm)]
      exact ar_u _ _ _ _ _ ih
    | inr hg =>
      have hp : p = n := Nat.le_antisymm (Nat.le_of_lt_succ h) hg
      rw [hp, sum_congr u t n (fun k hk => hu k (Nat.lt_succ_of_lt hk) (by rw [hp]; exact lt_ne k n hk))]
      rw [Nat.add_assoc, Nat.add_assoc, Nat.add_comm (u n) (t n)]

/-- The swap of i and j. -/
def sw (i j k : Nat) : Nat := cond (Nat.beq k i) j (cond (Nat.beq k j) i k)

theorem sw_i (i j : Nat) : sw i j i = j := by
  show cond (Nat.beq i i) j _ = j
  rw [bself i]; rfl

theorem sw_j (i j : Nat) : sw i j j = i := by
  show cond (Nat.beq j i) j (cond (Nat.beq j j) i j) = i
  cases h : Nat.beq j i with
  | true => show j = i; exact Nat.eq_of_beq_eq_true h
  | false => rw [bself]; rfl

theorem beq_ne (k i : Nat) (h : k ≠ i) : Nat.beq k i = false := by
  cases e : Nat.beq k i with
  | false => rfl
  | true => exact absurd (Nat.eq_of_beq_eq_true e) h

theorem sw_o (i j k : Nat) (hi : k ≠ i) (hj : k ≠ j) : sw i j k = k := by
  show cond (Nat.beq k i) j (cond (Nat.beq k j) i k) = k
  rw [beq_ne k i hi, beq_ne k j hj]; rfl

/-- **Swapping two places keeps the sum.** -/
theorem sum_swap (t : Nat -> Nat) (n i j : Nat) (hi : i < n) (hj : j < n) : sumF (fun k => t (sw i j k)) n = sumF t n := by
  cases Nat.decEq i j with
  | isTrue e =>
    apply sum_congr
    intro k _
    show t (cond (Nat.beq k i) j (cond (Nat.beq k j) i k)) = t k
    cases h1 : Nat.beq k i with
    | true => rw [Nat.eq_of_beq_eq_true h1, e]; rfl
    | false =>
      cases h2 : Nat.beq k j with
      | true => rw [Nat.eq_of_beq_eq_true h2, e]; rfl
      | false => rfl
  | isFalse ne =>
    -- u1 = t changed at i to t j; then u2 = u1 changed at j to t i = t o sw
    let u1 : Nat -> Nat := fun k => cond (Nat.beq k i) (t j) (t k)
    have e1 : sumF u1 n + t i = sumF t n + u1 i := sum_upd t u1 i n hi (fun k _ hk => by
      show cond (Nat.beq k i) (t j) (t k) = t k
      rw [beq_ne k i hk]; rfl)
    have e2 : sumF (fun k => t (sw i j k)) n + u1 j = sumF u1 n + t (sw i j j) := sum_upd u1 _ j n hj (fun k _ hk => by
      show t (sw i j k) = cond (Nat.beq k i) (t j) (t k)
      cases h1 : Nat.beq k i with
      | true => rw [Nat.eq_of_beq_eq_true h1, sw_i]; rfl
      | false => rw [sw_o i j k (fun e => by rw [e, bself] at h1; exact Bool.noConfusion h1) hk]; rfl)
    have hu1i : u1 i = t j := by show cond (Nat.beq i i) (t j) (t i) = t j; rw [bself]; rfl
    have hu1j : u1 j = t j := by
      show cond (Nat.beq j i) (t j) (t j) = t j
      cases Nat.beq j i <;> rfl
    rw [hu1j, sw_j] at e2
    rw [hu1i] at e1
    -- e2 : S + t j = U + t i ; e1 : U + t i = T + t j
    have e3 : sumF (fun k => t (sw i j k)) n + t j = sumF t n + t j := e2.trans e1
    exact Nat.le_antisymm (Found.Owf117.cancel_r _ _ _ (Nat.le_of_eq e3)) (Found.Owf117.cancel_r _ _ _ (Nat.le_of_eq e3.symm))

/-- **Renaming a gate and its input by a swap keeps the linear form.** -/
theorem lsum_sw (a : Nat -> Nat) (x : Nat -> Bool) (n i j : Nat) (hi : i < n) (hj : j < n) :
    lsum (fun k => a (sw i j k)) (fun k => x (sw i j k)) n = lsum a x n := by
  rw [lsum_sumF, lsum_sumF]
  exact sum_swap (fun k => cond (x k) (a k) 0) n i j hi hj

/-- The renamed gate. -/
def swG (i j : Nat) (g : Gate) : Gate := (fun k => g.1 (sw i j k), g.2)

theorem cnt_sw (x : Nat -> Bool) (n i j : Nat) (hi : i < n) (hj : j < n) :
    forall gs : List Gate, cnt n (fun k => x (sw i j k)) (gs.map (swG i j)) = cnt n x gs
  | [] => rfl
  | g :: gs => by
    show cond (g.2 (lsum (fun k => g.1 (sw i j k)) (fun k => x (sw i j k)) n)) 1 0 + cnt n (fun k => x (sw i j k)) (gs.map (swG i j)) =
      cond (g.2 (lsum g.1 x n)) 1 0 + cnt n x gs
    rw [lsum_sw g.1 x n i j hi hj, cnt_sw x n i j hi hj gs]

theorem per_sw (i j : Nat) : forall gs : List Gate, Per gs -> Per (gs.map (swG i j))
  | [], _ => fun _ h => nomatch h
  | g :: gs, hp => fun g' hg' => by
    cases hg' with
    | head => exact hp g (.head _)
    | tail _ h => exact per_sw i j gs (fun g'' h'' => hp g'' (.tail _ h'')) g' h

end Found.Pnp2776

#print axioms Found.Pnp2776.lsum_sumF
#print axioms Found.Pnp2776.sum_congr
#print axioms Found.Pnp2776.ar_u
#print axioms Found.Pnp2776.bself
#print axioms Found.Pnp2776.lt_ne
#print axioms Found.Pnp2776.sum_upd
#print axioms Found.Pnp2776.sw_i
#print axioms Found.Pnp2776.sw_j
#print axioms Found.Pnp2776.beq_ne
#print axioms Found.Pnp2776.sw_o
#print axioms Found.Pnp2776.sum_swap
#print axioms Found.Pnp2776.lsum_sw
#print axioms Found.Pnp2776.cnt_sw
#print axioms Found.Pnp2776.per_sw
