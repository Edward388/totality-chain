/-
  T330 piece 2772. found/Pnp2772 -- W53s attack (b2), step b2-2: dead gates.
  A gate (a, h) is dead on n inputs when every coefficient a i, i < n, is zero (deadB). Its linear form is then zero
  for every input (lsum_dead), so its value does not depend on the input. The gate count splits into the live gates
  and the dead gates (cnt_split), and the dead part is the same at every input (cnt_dead). So an input with a zero
  that keeps the count of the live gates mod 2 and mod 3 keeps the count of the whole list (live_wit). Together with
  the restriction of Pnp2770 (fixing inputs to one turns gates whose support lies in the fixed inputs into dead
  gates), only gates meeting the free inputs need to be beaten.
    * deadB, lsum_dead, liveL, deadL, cnt_split, cnt_dead, md_eq_add, live_wit.
  CIC dependence: none.
-/
import found.Pnp2770
namespace Found.Pnp2772
set_option autoImplicit false
open LibMod (md)
open Found.Pnp2579 (Gate gval)
open Found.Pnp2578 (lsum)
open Found.Pnp2589 (cnt)

/-- All coefficients below n are zero. -/
def deadB (a : Nat -> Nat) : Nat -> Bool
  | 0 => true
  | n + 1 => deadB a n && Nat.beq (a n) 0

theorem lsum_dead (a : Nat -> Nat) (x : Nat -> Bool) : forall n, deadB a n = true -> lsum a x n = 0
  | 0, _ => rfl
  | n + 1, h => by
    have h1 : deadB a n = true := Found.Pnp2665.and_l h
    have h2 : a n = 0 := Nat.eq_of_beq_eq_true (Found.Pnp2665.and_r h)
    show lsum a x n + cond (x n) (a n) 0 = 0
    rw [lsum_dead a x n h1, h2]
    cases x n <;> rfl

def liveL (n : Nat) : List Gate -> List Gate
  | [] => []
  | g :: gs => cond (deadB g.1 n) (liveL n gs) (g :: liveL n gs)

def deadL (n : Nat) : List Gate -> List Gate
  | [] => []
  | g :: gs => cond (deadB g.1 n) (g :: deadL n gs) (deadL n gs)

theorem cnt_split (n : Nat) (x : Nat -> Bool) : forall gs : List Gate, cnt n x gs = cnt n x (liveL n gs) + cnt n x (deadL n gs)
  | [] => rfl
  | g :: gs => by
    show cond (gval n g x) 1 0 + cnt n x gs =
      cnt n x (cond (deadB g.1 n) (liveL n gs) (g :: liveL n gs)) + cnt n x (cond (deadB g.1 n) (g :: deadL n gs) (deadL n gs))
    rw [cnt_split n x gs]
    cases deadB g.1 n with
    | true =>
      show cond (gval n g x) 1 0 + (cnt n x (liveL n gs) + cnt n x (deadL n gs)) =
        cnt n x (liveL n gs) + (cond (gval n g x) 1 0 + cnt n x (deadL n gs))
      generalize cond (gval n g x) 1 0 = c
      generalize cnt n x (liveL n gs) = p
      generalize cnt n x (deadL n gs) = q
      lib_nat
    | false =>
      show cond (gval n g x) 1 0 + (cnt n x (liveL n gs) + cnt n x (deadL n gs)) =
        (cond (gval n g x) 1 0 + cnt n x (liveL n gs)) + cnt n x (deadL n gs)
      rw [Nat.add_assoc]

theorem cnt_dead (n : Nat) (x y : Nat -> Bool) : forall gs : List Gate, cnt n x (deadL n gs) = cnt n y (deadL n gs)
  | [] => rfl
  | g :: gs => by
    cases hd : deadB g.1 n with
    | true =>
      show cnt n x (cond (deadB g.1 n) (g :: deadL n gs) (deadL n gs)) = cnt n y (cond (deadB g.1 n) (g :: deadL n gs) (deadL n gs))
      rw [hd]
      show cond (g.2 (lsum g.1 x n)) 1 0 + cnt n x (deadL n gs) = cond (g.2 (lsum g.1 y n)) 1 0 + cnt n y (deadL n gs)
      rw [lsum_dead g.1 x n hd, lsum_dead g.1 y n hd, cnt_dead n x y gs]
    | false =>
      show cnt n x (cond (deadB g.1 n) (g :: deadL n gs) (deadL n gs)) = cnt n y (cond (deadB g.1 n) (g :: deadL n gs) (deadL n gs))
      rw [hd]
      exact cnt_dead n x y gs

theorem md_eq_add (k A A' C : Nat) (hk : 0 < k) (h : md k A = md k A') : md k (A + C) = md k (A' + C) := by
  rw [LibMod.md_add (hn := hk), h, <- LibMod.md_add (hn := hk)]

/-- **Beating the live gates beats the whole list.** -/
theorem live_wit (n : Nat) (gs : List Gate) (x : Nat -> Bool)
    (h2 : md 2 (cnt n x (liveL n gs)) = md 2 (cnt n (fun _ => true) (liveL n gs)))
    (h3 : md 3 (cnt n x (liveL n gs)) = md 3 (cnt n (fun _ => true) (liveL n gs))) :
    md 2 (cnt n x gs) = md 2 (cnt n (fun _ => true) gs) /\ md 3 (cnt n x gs) = md 3 (cnt n (fun _ => true) gs) := by
  rw [cnt_split n x gs, cnt_split n (fun _ => true) gs, cnt_dead n x (fun _ => true) gs]
  exact ⟨md_eq_add 2 _ _ _ (Nat.zero_lt_succ 1) h2, md_eq_add 3 _ _ _ (Nat.zero_lt_succ 2) h3⟩

end Found.Pnp2772

#print axioms Found.Pnp2772.lsum_dead
#print axioms Found.Pnp2772.cnt_split
#print axioms Found.Pnp2772.cnt_dead
#print axioms Found.Pnp2772.md_eq_add
#print axioms Found.Pnp2772.live_wit
