/-
  T330 piece 2798. found/Pnp2798 -- W53s attack (b2), step b2-8: bounded fan-in separating lists are large.
  If every gate of a separating period-6 list has at most F nonzero coefficients in the window after the first
  block, the fan-in sum of sep_fan (Pnp2784) is at most |gs| F (gsum_le), so q (B + 1) <= |gs| F (sep_fanin): with
  blocks of 10 (B + 1) inputs and q + 1 = n / (10 (B + 1)) this is |gs| >= (n/10 - B - 1) / F. Bounded fan-in
  therefore forces about n / (10 F) gates; the remaining case of W53s is gates of large fan-in.
    * gsum_le, sep_fanin.
  CIC dependence: none.
-/
import found.Pnp2797
namespace Found.Pnp2798
set_option autoImplicit false
open Found.Pnp2579 (Gate)
open Found.Pnp2678 (Per Sep)
open Found.Pnp2780 (gsum nz)

theorem gsum_le (h : Gate -> Nat) (F : Nat) : forall gs : List Gate, (forall g, List.Mem g gs -> h g ≤ F) -> gsum h gs ≤ gs.length * F
  | [], _ => Nat.zero_le _
  | g :: gs, hg => by
    show h g + gsum h gs ≤ (gs.length + 1) * F
    rw [Nat.succ_mul, Nat.add_comm (gs.length * F) F]
    exact Nat.add_le_add (hg g (.head _)) (gsum_le h F gs (fun g' h' => hg g' (.tail _ h')))

/-- **Bounded fan-in separating lists are large.** -/
theorem sep_fanin (B q j F : Nat) (hq : 10 * (B + 1) * (q + 1) ≤ 10 * (B + 1) + j) (gs : List Gate) (hp : Per gs)
    (hF : forall g, List.Mem g gs -> nz g.1 (10 * (B + 1)) (10 * (B + 1) * q) ≤ F)
    (hs : Sep (10 * (B + 1) + j) gs) : q * (B + 1) ≤ gs.length * F :=
  Nat.le_trans (Found.Pnp2784.sep_fan B q j hq gs hp hs) (gsum_le _ F gs hF)

end Found.Pnp2798

#print axioms Found.Pnp2798.gsum_le
#print axioms Found.Pnp2798.sep_fanin
