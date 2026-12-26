/-
  T330 piece 2661. found/Pnp2661 -- W53s attack (r), step r3: period-2 gates plus a few arbitrary period-6 gates.
  A circuit with top MOD_6 (accepting set {0}) over t_Q period-6 gates whose coefficient vectors lie in a list as
  (|as| = t_Q, any support) and any number of period-2 gates, computing AND_N with N = 10 (t_Q + 1) * 2B, satisfies
  the exponential bound of Pnp2659 for the period-2 gates on 2B inputs (w53q_and):
      2^B <= 1 + K + K^2,  K = 1 + t_2 * 4 (1 + 2B + 4B^2).
  Proof: the zero-sum blocks of Pnp2645 make every block sum of the listed gates 0 mod 6 (Pnp2653.bsum_large), so
  after the substitution those gates are constants (const_cnt) and join the constant c; the period-2 gates stay
  period 2 (tg_per2); then Pnp2659.w53r_and. So exponential size is needed unless the circuit has at least about
  N / log N gates of period 6 that are not of period 2.
    * per_mulk, per_md, lsum_zero6, const_cnt, tg_per2, w53q_and.
  CIC dependence: none.
-/
import found.Pnp2660
namespace Found.Pnp2661
set_option autoImplicit false
open LibMod (md dv)
open Found.Pnp2579 (Gate gval)
open Found.Pnp2578 (lsum)
open Found.Pnp2647 (bsum xs)
open Found.Pnp2645 (blk blk_ok)
open Found.Pnp2651 (tg)

theorem per_mulk (k : Nat) (F : Nat -> Bool) (hp : forall v, F (v + k) = F v) (r : Nat) : forall q, F (r + k * q) = F r
  | 0 => rfl
  | q + 1 => by
    have e : r + k * (q + 1) = r + k * q + k := by lib_nat
    rw [e, hp, per_mulk k F hp r q]

theorem per_md (k : Nat) (F : Nat -> Bool) (hp : forall v, F (v + k) = F v) (v : Nat) : F v = F (md k v) := by
  have e : v = md k v + k * dv k v := by rw [Nat.add_comm]; exact LibMod.spec k v
  calc F v = F (md k v + k * dv k v) := congrArg F e
    _ = F (md k v) := per_mulk k F hp _ _

theorem lsum_zero6 (a : Nat -> Nat) (y : Nat -> Bool) : forall B, (forall b, b < B -> md 6 (a b) = 0) -> md 6 (lsum a y B) = 0
  | 0, _ => rfl
  | B + 1, h => by
    show md 6 (lsum a y B + cond (y B) (a B) 0) = 0
    have ih := lsum_zero6 a y B (fun b hb => h b (Nat.lt_succ_of_lt hb))
    cases y B
    · show md 6 (lsum a y B + 0) = 0
      rw [Nat.add_zero]; exact ih
    · show md 6 (lsum a y B + a B) = 0
      rw [Found.Pnp2560.md_off _ _ (h B (Nat.lt_succ_self B))]; exact ih

/-- **Gates with all coefficients 0 mod 6 contribute a constant.** -/
theorem const_cnt (B : Nat) (y : Nat -> Bool) : forall gs : List Gate,
    (forall g, List.Mem g gs -> (forall v, g.2 (v + 6) = g.2 v) /\ forall b, b < B -> md 6 (g.1 b) = 0) ->
    Found.Pnp2589.cnt B y gs = Found.Pnp2589.cnt B (fun _ => false) gs
  | [], _ => rfl
  | g :: gs, h => by
    have hg := h g (.head _)
    have v1 : gval B g y = g.2 0 := by
      show g.2 (lsum g.1 y B) = g.2 0
      rw [per_md 6 g.2 hg.1, lsum_zero6 g.1 y B hg.2]
    have v2 : gval B g (fun _ => false) = g.2 0 := by
      show g.2 (lsum g.1 (fun _ => false) B) = g.2 0
      rw [per_md 6 g.2 hg.1, lsum_zero6 g.1 (fun _ => false) B hg.2]
    show cond (gval B g y) 1 0 + Found.Pnp2589.cnt B y gs = cond (gval B g (fun _ => false)) 1 0 + Found.Pnp2589.cnt B (fun _ => false) gs
    rw [v1, v2, const_cnt B y gs (fun g' hg' => h g' (.tail _ hg'))]

theorem tg_per2 (sel : Nat -> Nat -> Bool) (W B : Nat) (g : Gate) (hp : forall v, g.2 (v + 2) = g.2 v) :
    forall v, (tg sel W B g).2 (v + 2) = (tg sel W B g).2 v := fun v => by
  show g.2 (v + 2 + Found.Pnp2647.rsum sel W g.1 B) = g.2 (v + Found.Pnp2647.rsum sel W g.1 B)
  rw [Nat.add_right_comm]; exact hp _

/-- **Period-2 gates plus a few period-6 gates: still exponential.** -/
theorem w53q_and (Bh c : Nat) (as : List (Nat -> Nat)) (gsQ gs2 : List Gate)
    (hQ : forall g, List.Mem g gsQ -> List.Mem g.1 as /\ forall v, g.2 (v + 6) = g.2 v)
    (h2 : forall g, List.Mem g gs2 -> forall v, g.2 (v + 2) = g.2 v)
    (hC : forall x, Nat.beq (md 6 (c + Found.Pnp2589.cnt (10 * (as.length + 1) * (2 * Bh)) x gsQ +
      Found.Pnp2589.cnt (10 * (as.length + 1) * (2 * Bh)) x gs2)) 0 = LibAccDagAnd.andB x (10 * (as.length + 1) * (2 * Bh))) :
    2 ^ Bh ≤ 1 + ((1 + gs2.length * (4 * (1 + (2 * Bh + 2 * Bh * (2 * Bh))))) +
      (1 + gs2.length * (4 * (1 + (2 * Bh + 2 * Bh * (2 * Bh))))) * (1 + gs2.length * (4 * (1 + (2 * Bh + 2 * Bh * (2 * Bh)))))) := by
  have hW : 10 * (as.length + 1) = (10 * as.length + 9) + 1 := by lib_nat
  generalize 10 * as.length + 9 = W' at hW
  rw [hW] at hC
  let sel : Nat -> Nat -> Bool := fun b r => blk as ((W' + 1) * b) r
  let B := 2 * Bh
  have hne : forall b, b < B -> Found.Pnp2643.anyB (sel b) (W' + 1) = true := fun b _ => by
    obtain ⟨j, hj, hs'⟩ := (blk_ok as ((W' + 1) * b)).2
    rw [hW] at hj
    exact Found.Pnp2643.anyB_true _ _ j hj hs'
  let c1 := Found.Pnp2589.cnt B (fun _ => false) (gsQ.map (tg sel (W' + 1) B))
  have hconst : forall y, Found.Pnp2589.cnt B y (gsQ.map (tg sel (W' + 1) B)) = c1 := fun y =>
    const_cnt B y _ (fun g' hg' => by
      obtain ⟨g, hg, e⟩ := Found.Pnp2653.mem_mapT _ g' gsQ hg'
      rw [<- e]
      exact ⟨Found.Pnp2651.tg_per sel (W' + 1) B g (hQ g hg).2,
        fun b _ => Found.Pnp2653.bsum_large as W' hW g.1 (hQ g hg).1 b⟩)
  have r := Found.Pnp2659.w53r_and Bh (c + c1) (gs2.map (tg sel (W' + 1) B))
    (fun g' hg' => by
      obtain ⟨g, hg, e⟩ := Found.Pnp2653.mem_mapT _ g' gs2 hg'
      rw [<- e]
      exact tg_per2 sel (W' + 1) B g (h2 g hg))
    (fun y => by
      have t := hC (xs sel B (W' + 1) y)
      rw [<- Found.Pnp2651.cnt_tg sel W' B y gsQ, <- Found.Pnp2651.cnt_tg sel W' B y gs2, hconst y,
        Found.Pnp2649.and_xs sel W' y B hne B (Nat.le_refl B)] at t
      exact t)
  rw [Found.Pnp2653.len_mapT] at r
  exact r

end Found.Pnp2661

#print axioms Found.Pnp2661.per_mulk
#print axioms Found.Pnp2661.per_md
#print axioms Found.Pnp2661.lsum_zero6
#print axioms Found.Pnp2661.const_cnt
#print axioms Found.Pnp2661.tg_per2
#print axioms Found.Pnp2661.w53q_and
