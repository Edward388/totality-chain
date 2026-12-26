/-
  T330 piece 2701. found/Pnp2701 -- W53s (s7d): the on-count form W53cnt.
  W53cnt k says: for large n, every period-6 gate list with at most n^k gates has an input with a zero that keeps
  the number of gates that are on both mod 2 and mod 3 (as at the all-ones input). By the Chinese remainder split
  (Pnp2698.sep_crt) such a list does not separate AND, so with Pnp2678.w53s_iff_sep, W53cnt k gives W53s k
  (w53cnt_w53s). This is the target of the count attacks (delta), (epsilon) of PNP_67 (s7d): unlike the value
  matchings of Pnp2692 and Pnp2695 it keeps only the count, so it is not limited to fewer gates than inputs.
    * W53cnt, w53cnt_w53s.
  CIC dependence: none.
-/
import found.Pnp2698
namespace Found.Pnp2701
set_option autoImplicit false
open LibMod (md)
open Found.Pnp2579 (Gate)
open Found.Pnp2589 (cnt)
open Found.Pnp2678 (Per Sep)
open Found.Pnp2612 (W53s)

/-- **The on-count statement.** -/
def W53cnt (k : Nat) : Prop :=
  Exists fun n0 : Nat => forall n, n0 ≤ n -> forall gs : List Gate, Per gs -> gs.length ≤ n ^ k ->
    Exists fun x : Nat -> Bool => Exists fun i => i < n /\ x i = false /\
      md 2 (cnt n x gs) = md 2 (cnt n (fun _ => true) gs) /\ md 3 (cnt n x gs) = md 3 (cnt n (fun _ => true) gs)

/-- **W53cnt k gives W53s k.** -/
theorem w53cnt_w53s (k : Nat) (h : W53cnt k) : W53s k :=
  (Found.Pnp2678.w53s_iff_sep k).mpr (match h with
    | ⟨n0, hn⟩ => ⟨n0, fun n hn0 gs hp hs =>
      Nat.lt_of_not_le (fun hle => match hn n hn0 gs hp hle with
        | ⟨x, i, hi, h0, h2, h3⟩ => Found.Pnp2698.sep_crt n gs x i hi h0 h2 h3 hs)⟩)

end Found.Pnp2701

#print axioms Found.Pnp2701.w53cnt_w53s
