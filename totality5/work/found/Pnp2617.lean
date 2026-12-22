/-
  T330 piece 2617. found/Pnp2617 -- W53s attack (b), step b2: MOD_2 bottom gates with a constant parity.
  If every bottom gate has period 2 and the parity of Pnp2614.xorG_par is constant (all summed coefficients even),
  then the count c + cnt has one parity on all inputs; at the all-ones input the MOD_6^{0} top accepts, so that
  parity is even (par_even), and then [c + cnt = 0 mod 6] = [c + cnt = 0 mod 3] (top_mod3). The top is a period-3
  function of the count, and Pnp2589.w53g_and gives 2^n <= 1 + K + K^2 (w53b_const).
    * md2_ev, md3_per, andB_true, lsum_even, top_mod3, par_even, w53b_const.
  CIC dependence: none.
-/
import found.Pnp2614
import found.Pnp2589
namespace Found.Pnp2617
set_option autoImplicit false
open LibMod (md)
open LibAccDagAnd (andB)
open Found.Pnp2578 (lsum)
open Found.Pnp2579 (Gate)
open Found.Pnp2589 (cnt w53g_and)
open Found.Pnp2595 (ev)
open Found.Pnp2614 (aS k0 ev_add ev_cnt2)

theorem md2_ev : forall v, Nat.beq (md 2 v) 0 = ev v
  | 0 => rfl
  | 1 => rfl
  | v + 2 => by
    rw [show v + 2 = v + 2 * 1 from rfl, LibMod.md_add_mul (Nat.succ_pos 1)]
    exact md2_ev v

theorem md3_per (v : Nat) : Nat.beq (md 3 (v + 3)) 0 = Nat.beq (md 3 v) 0 := by
  rw [show v + 3 = v + 3 * 1 from rfl, LibMod.md_add_mul (Nat.succ_pos 2)]

theorem andB_true : forall n, andB (fun _ => true) n = true
  | 0 => rfl
  | n + 1 => by show (andB (fun _ => true) n && true) = true; rw [andB_true n]; rfl

/-- With an even count, the MOD_6 test is the MOD_3 test. -/
theorem top_mod3 (S : Nat) (h2 : md 2 S = 0) : Nat.beq (md 6 S) 0 = Nat.beq (md 3 S) 0 := by
  cases h3 : Nat.beq (md 3 S) 0 with
  | true => rw [Found.Pnp2582.m6_of S h2 (Nat.eq_of_beq_eq_true h3)]; rfl
  | false =>
    cases h6 : Nat.beq (md 6 S) 0 with
    | false => rfl
    | true =>
      have e := Found.Pnp2582.m6_3 S (Nat.eq_of_beq_eq_true h6)
      rw [e] at h3; cases h3

theorem par_even (n c : Nat) (gs : List Gate) (hp2 : forall g, List.Mem g gs -> forall v, g.2 (v + 2) = g.2 v)
    (hev : forall x, ev (lsum (aS gs) x n) = true)
    (hC : forall x, Nat.beq (md 6 (c + cnt n x gs)) 0 = andB x n) (x : Nat -> Bool) : md 2 (c + cnt n x gs) = 0 := by
  have par : forall y, ev (c + cnt n y gs) = !(xor (ev c) (!(xor (k0 gs) false))) := fun y => by
    rw [ev_add, ev_cnt2 n y gs hp2, hev y]; rfl
  have one := hC (fun _ => true)
  rw [andB_true] at one
  have e1 : ev (c + cnt n (fun _ => true) gs) = true := by
    rw [<- md2_ev, Found.Pnp2582.m6_2 _ (Nat.eq_of_beq_eq_true one)]; rfl
  rw [par] at e1
  have e2 : ev (c + cnt n x gs) = true := by rw [par]; exact e1
  rw [<- md2_ev] at e2
  exact Nat.eq_of_beq_eq_true e2

/-- **MOD_2 bottom gates with constant parity: 2^n <= 1 + K + K^2.** -/
theorem w53b_const (n c : Nat) (gs : List Gate) (hp2 : forall g, List.Mem g gs -> forall v, g.2 (v + 2) = g.2 v)
    (hev : forall x, ev (lsum (aS gs) x n) = true)
    (hC : forall x, Nat.beq (md 6 (c + cnt n x gs)) 0 = andB x n) :
    2 ^ n ≤ 1 + ((1 + gs.length * (4 * (1 + (2 * n + 2 * n * (2 * n))))) +
      (1 + gs.length * (4 * (1 + (2 * n + 2 * n * (2 * n))))) * (1 + gs.length * (4 * (1 + (2 * n + 2 * n * (2 * n)))))) :=
  w53g_and n c (fun v => Nat.beq (md 3 v) 0) md3_per gs
    (fun g hg v => by
      have e : v + 6 = ((v + 2) + 2) + 2 := rfl
      rw [e, hp2 g hg, hp2 g hg, hp2 g hg])
    (fun x => by
      show Nat.beq (md 3 (c + cnt n x gs)) 0 = andB x n
      rw [<- top_mod3 _ (par_even n c gs hp2 hev hC x)]
      exact hC x)

end Found.Pnp2617

#print axioms Found.Pnp2617.md2_ev
#print axioms Found.Pnp2617.md3_per
#print axioms Found.Pnp2617.andB_true
#print axioms Found.Pnp2617.top_mod3
#print axioms Found.Pnp2617.par_even
#print axioms Found.Pnp2617.w53b_const
