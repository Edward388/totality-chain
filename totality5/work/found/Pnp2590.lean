/-
  T330 piece 2590. found/Pnp2590 -- W53 attack (f) closed: a MOD_6 top with accepting set Z_6 minus {0}.
  A circuit whose top accepts c + (number of true gates) not 0 mod 6, over t gates that are period-6 functions of
  linear forms, and which computes AND_n with n = 2^{a+1}, 2^a = r + 2, satisfies
  4^r <= 3^r (t(3 + 6n) + 1) or 2^n <= 1 + K + K^2 with K = 1 + 4t(1 + 2n + 4n^2) (w53c_and): by
  Pnp2582.split_top one prime component computes AND; the MOD_2 component is Pnp2586.w53f_pow2 (parity of the count is
  the XOR of the gates, par_cnt) and the MOD_3 component is Pnp2589.w53g_and.
    * lsum_congr, cnt_congr, md2_par, par_c1, par_cnt, per3_md, w53c_and.
  CIC dependence: none.
-/
import found.Pnp2589
import found.Pnp2586
namespace Found.Pnp2590
set_option autoImplicit false
open LibMod (md)
open Found.Pnp2578 (lsum)
open Found.Pnp2579 (Gate gval xorG)
open Found.Pnp2583 (par par_add)
open Found.Pnp2589 (cnt)

theorem lsum_congr (a : Nat -> Nat) (x y : Nat -> Bool) : forall n, (forall j, j < n -> x j = y j) -> lsum a x n = lsum a y n
  | 0, _ => rfl
  | n + 1, h => by
    show lsum a x n + cond (x n) (a n) 0 = lsum a y n + cond (y n) (a n) 0
    rw [lsum_congr a x y n (fun j hj => h j (Nat.lt_succ_of_lt hj)), h n (Nat.lt_succ_self n)]

theorem cnt_congr (n : Nat) (x y : Nat -> Bool) (h : forall j, j < n -> x j = y j) : forall gs : List Gate, cnt n x gs = cnt n y gs
  | [] => rfl
  | g :: gs => by
    show cond (g.2 (lsum g.1 x n)) 1 0 + cnt n x gs = cond (g.2 (lsum g.1 y n)) 1 0 + cnt n y gs
    rw [lsum_congr g.1 x y n h, cnt_congr n x y h gs]

theorem md2_step : forall S : Nat, (md 2 S = 0 /\ par S = false) \/ (md 2 S = 1 /\ par S = true)
  | 0 => Or.inl ⟨rfl, rfl⟩
  | S + 1 => by
    cases md2_step S with
    | inl h =>
      refine Or.inr ⟨?_, ?_⟩
      · show cond (Nat.beq (md 2 S + 1) 2) 0 (md 2 S + 1) = 1
        rw [h.1]; rfl
      · show (!(par S)) = true
        rw [h.2]; rfl
    | inr h =>
      refine Or.inl ⟨?_, ?_⟩
      · show cond (Nat.beq (md 2 S + 1) 2) 0 (md 2 S + 1) = 0
        rw [h.1]; rfl
      · show (!(par S)) = false
        rw [h.2]; rfl

theorem md2_par (S : Nat) : (!(Nat.beq (md 2 S) 0)) = par S := by
  cases md2_step S with
  | inl h => rw [h.1, h.2]; rfl
  | inr h => rw [h.1, h.2]; rfl

theorem par_c1 (b : Bool) : par (cond b 1 0) = b := by cases b <;> rfl

theorem par_cnt (n : Nat) (x : Nat -> Bool) : forall gs : List Gate, par (cnt n x gs) = xorG n gs x
  | [] => rfl
  | g :: gs => by
    show par (cond (gval n g x) 1 0 + cnt n x gs) = xor (gval n g x) (xorG n gs x)
    rw [par_add, par_c1, par_cnt n x gs]

theorem per3_md (v : Nat) : (!(Nat.beq (md 3 (v + 3)) 0)) = (!(Nat.beq (md 3 v) 0)) := by
  have e : md 3 (v + 3 * 1) = md 3 v := LibMod.md_add_mul (Nat.succ_pos 2) v 1
  rw [show v + 3 = v + 3 * 1 from rfl, e]

/-- **W53 attack (f) closed: accepting set Z_6 minus {0}.** -/
theorem w53c_and (a r : Nat) (hr : 2 ^ a = r + 2) (c : Nat) (gs : List Gate)
    (hp : forall g, List.Mem g gs -> forall v, g.2 (v + 6) = g.2 v)
    (hC : forall x, (!(Nat.beq (md 6 (c + cnt (2 ^ (a + 1)) x gs)) 0)) = LibAccDagAnd.andB x (2 ^ (a + 1))) :
    4 ^ r ≤ 3 ^ r * (gs.length * (3 + 6 * 2 ^ (a + 1)) + 1) \/
    2 ^ (2 ^ (a + 1)) ≤ 1 + ((1 + gs.length * (4 * (1 + (2 * 2 ^ (a + 1) + 2 * 2 ^ (a + 1) * (2 * 2 ^ (a + 1)))))) +
      (1 + gs.length * (4 * (1 + (2 * 2 ^ (a + 1) + 2 * 2 ^ (a + 1) * (2 * 2 ^ (a + 1)))))) *
      (1 + gs.length * (4 * (1 + (2 * 2 ^ (a + 1) + 2 * 2 ^ (a + 1) * (2 * 2 ^ (a + 1))))))) := by
  cases Found.Pnp2582.split_top (2 ^ (a + 1)) (fun x => c + cnt (2 ^ (a + 1)) x gs)
    (fun x y h => by show c + cnt _ x gs = c + cnt _ y gs; rw [cnt_congr _ x y h gs]) hC with
  | inl h2 =>
    refine Or.inl (Found.Pnp2586.w53f_pow2 a r hr (par c) gs hp (fun x => ?_))
    rw [<- par_cnt, <- par_add, <- md2_par]
    exact h2 x
  | inr h3 =>
    exact Or.inr (Found.Pnp2589.w53g_and (2 ^ (a + 1)) c (fun v => !(Nat.beq (md 3 v) 0)) per3_md gs hp h3)

end Found.Pnp2590

#print axioms Found.Pnp2590.lsum_congr
#print axioms Found.Pnp2590.cnt_congr
#print axioms Found.Pnp2590.md2_step
#print axioms Found.Pnp2590.md2_par
#print axioms Found.Pnp2590.par_c1
#print axioms Found.Pnp2590.par_cnt
#print axioms Found.Pnp2590.per3_md
#print axioms Found.Pnp2590.w53c_and
