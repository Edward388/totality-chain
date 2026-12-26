/-
  T330 piece 2651. found/Pnp2651 -- W53s attack (l), step l4b: gates after the block substitution.
  A gate (a, F) becomes tg (a, F) = (bsum a, v => F (v + rsum a B)): it is still period 6 (tg_per) and takes the
  value of the original gate on the substituted inputs (gval_tg), so the gate count of the circuit is unchanged
  (cnt_tg). Its support can only shrink (supp_bsum: supp (bsum a) B <= supp a (W B)), and a gate whose block sums
  are all 0 mod 6 (the large-support gates, by Pnp2645) gets support 0 (supp_zero).
    * zero_sum, cntF_split, cntF_zero, mem6_false, win_mem, supp_bsum, supp_zero, tg, tg_per, gval_tg, cnt_tg.
  CIC dependence: none.
-/
import found.Pnp2650
import found.Pnp2639
namespace Found.Pnp2651
set_option autoImplicit false
open LibMod (md)
open Found.Pnp2579 (Gate gval)
open Found.Pnp2625 (cntF)
open Found.Pnp2633 (mem6)
open Found.Pnp2647 (sumF bsum rsum xs lsum_xs)

theorem zero_sum (f : Nat -> Nat) : forall W, (forall r, r < W -> md 6 (f r) = 0) -> md 6 (sumF f W) = 0
  | 0, _ => rfl
  | W + 1, h => by
    show md 6 (sumF f W + f W) = 0
    rw [Found.Pnp2560.md_off _ _ (h W (Nat.lt_succ_self W)), zero_sum f W (fun r hr => h r (Nat.lt_succ_of_lt hr))]

theorem cntF_split (p : Nat -> Bool) (n : Nat) : forall W, cntF p (n + W) = cntF p n + cntF (fun r => p (n + r)) W
  | 0 => rfl
  | W + 1 => by
    show cntF p (n + W) + cond (p (n + W)) 1 0 = cntF p n + (cntF (fun r => p (n + r)) W + cond (p (n + W)) 1 0)
    rw [cntF_split p n W, Nat.add_assoc]

theorem cntF_zero (p : Nat -> Bool) : forall W, cntF p W = 0 -> forall r, r < W -> p r = false
  | 0, _, r, hr => absurd hr (Nat.not_lt_zero r)
  | W + 1, h, r, hr => by
    have h' : cntF p W + cond (p W) 1 0 = 0 := h
    cases e : p W with
    | true => rw [e] at h'; cases h'
    | false =>
      rw [e] at h'
      cases Found.Pnp2558.le_cases r W (Nat.le_of_lt_succ hr) with
      | inl er => rw [er]; exact e
      | inr hl => exact cntF_zero p W h' r hl

theorem mem6_false (v : Nat) (h : mem6 (fun _ => v) 0 = false) : md 6 v = 0 := by
  have h2 : Nat.beq (md 6 v) 0 = true := by
    have h3 : (!(Nat.beq (md 6 v) 0)) = false := h
    revert h3; cases Nat.beq (md 6 v) 0 <;> intro h3 <;> first | rfl | cases h3
  exact LibMod.beq_true h2

theorem cond_md (s : Bool) (v : Nat) (h : md 6 v = 0) : md 6 (cond s v 0) = 0 := by
  cases s
  · rfl
  · exact h

/-- A window whose block sum is nonzero mod 6 has a nonzero coefficient. -/
theorem win_mem (sel : Nat -> Nat -> Bool) (W : Nat) (a : Nat -> Nat) (b : Nat) :
    cond (mem6 (bsum sel W a) b) 1 0 ≤ cntF (fun r => mem6 a (W * b + r)) W := by
  cases e : cntF (fun r => mem6 a (W * b + r)) W with
  | succ k =>
    cases mem6 (bsum sel W a) b
    · exact Nat.zero_le _
    · exact Nat.succ_le_succ (Nat.zero_le k)
  | zero =>
    have hz := cntF_zero _ W e
    have hb : md 6 (bsum sel W a b) = 0 :=
      zero_sum _ W (fun r hr => cond_md _ _ (mem6_false (a (W * b + r)) (hz r hr)))
    have hm : mem6 (bsum sel W a) b = false := by
      show (!(Nat.beq (md 6 (bsum sel W a b)) 0)) = false
      rw [hb]; rfl
    rw [hm]; exact Nat.le_refl 0

/-- **Supports shrink under the block substitution.** -/
theorem supp_bsum (sel : Nat -> Nat -> Bool) (W : Nat) (a : Nat -> Nat) : forall B,
    cntF (mem6 (bsum sel W a)) B ≤ cntF (mem6 a) (W * B)
  | 0 => Nat.le_refl 0
  | B + 1 => by
    show cntF (mem6 (bsum sel W a)) B + cond (mem6 (bsum sel W a) B) 1 0 ≤ cntF (mem6 a) (W * B + W)
    rw [cntF_split]
    exact Nat.add_le_add (supp_bsum sel W a B) (win_mem sel W a B)

/-- **A gate with all block sums 0 mod 6 has support 0.** -/
theorem supp_zero (f : Nat -> Nat) : forall B, (forall b, b < B -> md 6 (f b) = 0) -> cntF (mem6 f) B = 0
  | 0, _ => rfl
  | B + 1, h => by
    show cntF (mem6 f) B + cond (!(Nat.beq (md 6 (f B)) 0)) 1 0 = 0
    rw [supp_zero f B (fun b hb => h b (Nat.lt_succ_of_lt hb)), h B (Nat.lt_succ_self B)]
    rfl

/-- The gate after the substitution. -/
def tg (sel : Nat -> Nat -> Bool) (W B : Nat) (g : Gate) : Gate :=
  (bsum sel W g.1, fun v => g.2 (v + rsum sel W g.1 B))

theorem tg_per (sel : Nat -> Nat -> Bool) (W B : Nat) (g : Gate) (hp : forall v, g.2 (v + 6) = g.2 v) :
    forall v, (tg sel W B g).2 (v + 6) = (tg sel W B g).2 v := fun v => by
  show g.2 (v + 6 + rsum sel W g.1 B) = g.2 (v + rsum sel W g.1 B)
  rw [Nat.add_right_comm]; exact hp _

/-- **The substituted gate has the original value.** -/
theorem gval_tg (sel : Nat -> Nat -> Bool) (W' B : Nat) (g : Gate) (y : Nat -> Bool) :
    gval B (tg sel (W' + 1) B g) y = gval ((W' + 1) * B) g (xs sel B (W' + 1) y) := by
  show g.2 (Found.Pnp2578.lsum (bsum sel (W' + 1) g.1) y B + rsum sel (W' + 1) g.1 B) =
    g.2 (Found.Pnp2578.lsum g.1 (xs sel B (W' + 1) y) ((W' + 1) * B))
  rw [lsum_xs sel W' y g.1 B B (Nat.le_refl B)]

/-- **The gate count is unchanged.** -/
theorem cnt_tg (sel : Nat -> Nat -> Bool) (W' B : Nat) (y : Nat -> Bool) : forall gs : List Gate,
    Found.Pnp2589.cnt B y (gs.map (tg sel (W' + 1) B)) = Found.Pnp2589.cnt ((W' + 1) * B) (xs sel B (W' + 1) y) gs
  | [] => rfl
  | g :: gs => by
    show cond (gval B (tg sel (W' + 1) B g) y) 1 0 + Found.Pnp2589.cnt B y (gs.map (tg sel (W' + 1) B)) =
      cond (gval ((W' + 1) * B) g (xs sel B (W' + 1) y)) 1 0 + Found.Pnp2589.cnt ((W' + 1) * B) (xs sel B (W' + 1) y) gs
    rw [gval_tg, cnt_tg sel W' B y gs]

end Found.Pnp2651

#print axioms Found.Pnp2651.zero_sum
#print axioms Found.Pnp2651.cntF_split
#print axioms Found.Pnp2651.cntF_zero
#print axioms Found.Pnp2651.mem6_false
#print axioms Found.Pnp2651.cond_md
#print axioms Found.Pnp2651.win_mem
#print axioms Found.Pnp2651.supp_bsum
#print axioms Found.Pnp2651.supp_zero
#print axioms Found.Pnp2651.tg_per
#print axioms Found.Pnp2651.gval_tg
#print axioms Found.Pnp2651.cnt_tg
