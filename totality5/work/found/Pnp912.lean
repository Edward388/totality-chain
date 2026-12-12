/-
  T330 piece 912. found/Pnp912 -- the cost of a record loop (route (a)-2, route R1: the universal
  check must run in time linear in the record length; a loop of Pnp904 whose body costs at most cb
  steps per record costs at most r (cb + 2) + 1 steps for r records).

  As Pnp904.recloop_acc with the body bound: from K = r ones the loop reaches Done in N steps with
  N <= r (cb + 2) + 1 (recloop_cost).
    * cost_step, recloop_cost.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp904

namespace Found.Pnp912

open Found.Pnp20 (upd upd_same upd_other)
open Found.Pnp774 (IIns inthI)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_pop_nil irun1_jmp)
open Found.Pnp810 (trs)
open Found.Pnp904 (RecLoop pop_one)

theorem cost_step (N2 N4 cb r : Nat) (h2 : N2 <= cb) (h4 : N4 <= r * (cb + 2) + 1) :
    1 + N2 + 1 + N4 <= (r + 1) * (cb + 2) + 1 := by
  have e : (r + 1) * (cb + 2) + 1 = 1 + cb + 1 + (r * (cb + 2) + 1) := by lib_nat
  rw [e]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_left h2 1) 1) h4

section
variable (xs : List (List Bool)) (q : List IIns) (o K Done E T cb : Nat)
  (Inv : Nat -> (Nat -> List Bool) -> Prop) (G : Nat -> Prop)
  (hK : forall t x x', Inv t x -> (forall i, Nat.beq i K = false -> x' i = x i) -> Inv t x')
  (hg : forall t x, t < T -> Inv t x -> G t ->
    Exists fun N => Exists fun y => N <= cb /\ IRuns xs q N (o + 1) x E y /\ Inv (t + 1) y /\ y K = x K)

include hK hg in
theorem recloop_cost (h : RecLoop q o K Done E) :
    forall (r s : Nat) (x : Nat -> List Bool), s + r = T -> Inv s x -> x K = trs r ->
      (forall t, s <= t -> t < T -> G t) ->
      Exists fun N => Exists fun y => N <= r * (cb + 2) + 1 /\ IRuns xs q N o x Done y /\ Inv T y
  | 0, s, x, e, hi, hx, _ => ⟨1, x, by show 1 <= 0 * (cb + 2) + 1; rw [Nat.zero_mul]; exact Nat.le_refl 1,
      irun1_pop_nil xs q o K Done (o + 1) (o + 1) h.pk x hx, by
      have e2 : s = T := e
      rw [← e2]; exact hi⟩
  | r + 1, s, x, e, hi, hx, hG => by
    have hs : s < T := Found.Pnp885.lt_of_add s r T e
    have R1 := pop_one xs q o K Done E h r x hx
    have i1 : Inv s (upd x K (trs r)) := hK s x _ hi (fun i hi' => upd_other x K i _ hi')
    obtain ⟨N2, y2, c2, R2, i2, k2⟩ := hg s _ hs i1 (hG s (Nat.le_refl s) hs)
    have R3 := irun1_jmp xs q E o h.jb y2
    have k3 : y2 K = trs r := by rw [k2, upd_same]
    obtain ⟨N4, y, c4, R4, i4⟩ := recloop_cost h r (s + 1) y2 (by rw [← e]; exact Found.Pnp885.ar_shift s r) i2 k3
      (fun t ht ht' => hG t (Nat.le_of_succ_le ht) ht')
    exact ⟨_, y, cost_step N2 N4 cb r c2 c4, iruns_seq xs q _ N4 o o Done x y2 y
      (iruns_seq xs q _ 1 o E o x y2 y2 (iruns_seq xs q 1 N2 o (o + 1) E x _ y2 R1 R2) R3) R4, i4⟩

end

end Found.Pnp912

#print axioms Found.Pnp912.cost_step
#print axioms Found.Pnp912.recloop_cost
