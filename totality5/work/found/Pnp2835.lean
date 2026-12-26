/-
  T330 piece 2835. found/Pnp2835 -- W53s attack (b1b), step b1b-2a: one colour everywhere gives an exponential bound.
  If the mod 3 colour cut3 (Pnp2832) holds at every input with a zero, then AND_n is a period-3 function of the count
  of gates that are on (the test "count = all-ones count mod 3"), so the closed MOD_3 case Pnp2589.w53g_and applies:
  2^n <= 1 + K + K^2 with K = 1 + 4t(1 + 2n + 4n^2) (mono3_exp). The mod 2 colour is the next step (mono2_exp, via
  Pnp2586.w53f_pow2). This is the first disjunct of the target W53col of attack (b1b) (PNP_67): a large restriction
  coloured by one prime alone forces exponentially many gates.
    * md3_add3, T3, T3_per, cnt_one, mono3_exp.
  CIC dependence: none.
-/
import found.Pnp2834
namespace Found.Pnp2835
set_option autoImplicit false
open LibMod (md)
open Found.Pnp2579 (Gate)
open Found.Pnp2589 (cnt)

theorem md3_add3 (v : Nat) : md 3 (v + 3) = md 3 v := LibMod.md_add_mul (Nat.succ_pos 2) v 1

/-- The mod 3 test against a fixed count C1. -/
def T3 (C1 v : Nat) : Bool := Nat.beq (md 3 v) (md 3 C1)

theorem T3_per (C1 v : Nat) : T3 C1 (v + 3) = T3 C1 v := by
  unfold T3; rw [md3_add3]

theorem cnt_one (n : Nat) (gs : List Gate) (x : Nat -> Bool) (hx : LibAccDagAnd.andB x n = true) :
    cnt n x gs = cnt n (fun _ => true) gs :=
  Found.Pnp2678.cnt_congr n x (fun _ => true) (fun k hk => Found.Pnp2832.andB_true x n k hk hx) gs

/-- **Colour mod 3 at every input with a zero forces exponentially many gates.** -/
theorem mono3_exp (n : Nat) (gs : List Gate) (hp : forall g, List.Mem g gs -> forall v, g.2 (v + 6) = g.2 v)
    (h3 : forall y, LibAccDagAnd.andB y n = false -> Found.Pnp2832.cut3 n gs y = true) :
    2 ^ n ≤ 1 + ((1 + gs.length * (4 * (1 + (2 * n + 2 * n * (2 * n))))) +
      (1 + gs.length * (4 * (1 + (2 * n + 2 * n * (2 * n))))) * (1 + gs.length * (4 * (1 + (2 * n + 2 * n * (2 * n)))))) :=
  Found.Pnp2589.w53g_and n 0 (T3 (cnt n (fun _ => true) gs)) (T3_per _) gs hp (fun x => by
    rw [Nat.zero_add]
    cases hx : LibAccDagAnd.andB x n with
    | true => rw [cnt_one n gs x hx]; exact Found.Pnp2825.beq_self _
    | false =>
      have c := h3 x hx
      unfold Found.Pnp2832.cut3 at c
      unfold T3
      cases hb : Nat.beq (md 3 (cnt n x gs)) (md 3 (cnt n (fun _ => true) gs)) with
      | false => rfl
      | true => rw [hb] at c; exact nomatch c)

end Found.Pnp2835

#print axioms Found.Pnp2835.md3_add3
#print axioms Found.Pnp2835.T3_per
#print axioms Found.Pnp2835.cnt_one
#print axioms Found.Pnp2835.mono3_exp
