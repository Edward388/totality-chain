/-
  T330 piece 750. found/Pnp750 -- the skeleton entry from the heights (route (a)-2, step (v'): the
  skeleton of block w + 1 is computed from the heights after block w).

  The bottom of the window of a stack of height h is h - b (bot_len) and the window has length
  h - (h - b) (top_len'). skN b hgt k lists, for the registers r < k, the pair
  (hgt r - b, hgt r - (hgt r - b)); with the true heights at the start of block w it is the true
  skeleton entry skT w (skN_ok). The local rule therefore outputs, with the node value, the
  skeleton entry of the next block, and the skeleton check H (j + 1) = sk (u j) of Pnp737 compares
  lists of numbers.
    * skN; bot_len, top_len', skL_congr, skN_ok.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp749

namespace Found.Pnp750

open Found.Pnp20 (Ins Cfg)
open Found.Pnp671 (top bot)
open Found.Pnp701 (St)
open Found.Pnp714 (beta)
open Found.Pnp732 (add_sub_l sub_ss)
open Found.Pnp740 (skL skT)
open Found.Pnp746 (len_tb)
open Found.Pnp749 (zero_sub')

theorem bot_len : forall (b : Nat) (u : List Bool), (bot b u).length = u.length - b
  | 0, _ => rfl
  | b + 1, [] => (zero_sub' (b + 1)).symm
  | b + 1, _ :: u => by
    show (bot b u).length = u.length + 1 - (b + 1)
    rw [sub_ss]
    exact bot_len b u

theorem top_len' (b : Nat) (u : List Bool) : (top b u).length = u.length - (u.length - b) := by
  rw [<- bot_len b u]
  have e := len_tb b u
  rw [e, Nat.add_comm, add_sub_l]

theorem skL_congr (f g : Nat -> Prod Nat Nat) : forall k, (forall r, r < k -> f r = g r) -> skL f k = skL g k
  | 0, _ => rfl
  | k + 1, h => by
    show skL f k ++ [f k] = skL g k ++ [g k]
    rw [skL_congr f g k (fun r hr => h r (Nat.lt_succ_of_lt hr)), h k (Nat.lt_succ_self k)]

/-- The skeleton entry from the heights. -/
def skN (b : Nat) (hgt : Nat -> Nat) (k : Nat) : List (Prod Nat Nat) :=
  skL (fun r => (hgt r - b, hgt r - (hgt r - b))) k

theorem skN_ok (p : List Ins) (b : Nat) (c : Cfg) (k w : Nat) (hgt : Nat -> Nat)
    (hh : forall r, r < k -> hgt r = ((St p b c w).regs r).length) :
    skN b hgt k = skT p b c k w :=
  skL_congr _ _ k (fun r hr => by
    show (hgt r - b, hgt r - (hgt r - b)) = (beta p b c r w, (top b ((St p b c w).regs r)).length)
    rw [hh r hr, top_len']
    show (_, _) = ((bot b ((St p b c w).regs r)).length, _)
    rw [bot_len])

end Found.Pnp750

#print axioms Found.Pnp750.bot_len
#print axioms Found.Pnp750.top_len'
#print axioms Found.Pnp750.skL_congr
#print axioms Found.Pnp750.skN_ok
