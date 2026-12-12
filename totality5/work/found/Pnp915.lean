/-
  T330 piece 915. found/Pnp915 -- the cost of a rejecting record loop (route (a)-2, route R1: the
  universal check must stop within its time bound on rejecting records too; a loop of Pnp904 whose
  body costs at most cb steps per record, both when it passes and when it fails, reaches Bad within
  r (cb + 2) + 1 steps from r records).
    * rej_last, rej_step, recloop_rej_cost.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp912

namespace Found.Pnp915

open Found.Pnp20 (upd upd_same upd_other)
open Found.Pnp774 (IIns inthI)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_jmp)
open Found.Pnp810 (trs)
open Found.Pnp904 (RecLoop pop_one)

theorem rej_last (N2 cb r : Nat) (h2 : N2 <= cb) : 1 + N2 <= (r + 1) * (cb + 2) + 1 := by
  have e : (r + 1) * (cb + 2) + 1 = 1 + cb + (r * (cb + 2) + 2) := by lib_nat
  rw [e]
  exact Nat.le_trans (Nat.add_le_add_left h2 1) (Nat.le_add_right _ _)

theorem rej_step (N2 N4 cb r : Nat) (h2 : N2 <= cb) (h4 : N4 <= r * (cb + 2) + 1) :
    1 + N2 + 1 + N4 <= (r + 1) * (cb + 2) + 1 := Found.Pnp912.cost_step N2 N4 cb r h2 h4

section
variable (xs : List (List Bool)) (q : List IIns) (o K Done E Bad T cb : Nat)
  (Inv : Nat -> (Nat -> List Bool) -> Prop) (G : Nat -> Prop)
  (hK : forall t x x', Inv t x -> (forall i, Nat.beq i K = false -> x' i = x i) -> Inv t x')
  (hg : forall t x, t < T -> Inv t x -> G t ->
    Exists fun N => Exists fun y => N <= cb /\ IRuns xs q N (o + 1) x E y /\ Inv (t + 1) y /\ y K = x K)
  (hb : forall t x, t < T -> Inv t x -> (G t -> False) ->
    Exists fun N => Exists fun y => N <= cb /\ IRuns xs q N (o + 1) x Bad y)

include hK hg hb in
theorem recloop_rej_cost (h : RecLoop q o K Done E) (t0 : Nat) (ht0 : t0 < T) (hn : G t0 -> False) :
    forall (r s : Nat) (x : Nat -> List Bool), s + r = T -> s <= t0 -> Inv s x -> x K = trs r ->
      (forall t, s <= t -> t < t0 -> G t) ->
      Exists fun N => Exists fun y => N <= r * (cb + 2) + 1 /\ IRuns xs q N o x Bad y
  | 0, s, _, e, hs, _, _, _ => by
    have e2 : s = T := e
    rw [e2] at hs
    exact absurd (Nat.lt_of_le_of_lt hs ht0) (Nat.lt_irrefl T)
  | r + 1, s, x, e, hs, hi, hx, hG => by
    have hsT : s < T := Found.Pnp885.lt_of_add s r T e
    have R1 := pop_one xs q o K Done E h r x hx
    have i1 : Inv s (upd x K (trs r)) := hK s x _ hi (fun i hi' => upd_other x K i _ hi')
    cases Nat.lt_or_ge s t0 with
    | inl lt =>
      obtain ⟨N2, y2, c2, R2, i2, k2⟩ := hg s _ hsT i1 (hG s (Nat.le_refl s) lt)
      have R3 := irun1_jmp xs q E o h.jb y2
      have k3 : y2 K = trs r := by rw [k2, upd_same]
      obtain ⟨N4, y, c4, R4⟩ := recloop_rej_cost h t0 ht0 hn r (s + 1) y2 (by rw [← e]; exact Found.Pnp885.ar_shift s r) lt i2 k3
        (fun t ht ht' => hG t (Nat.le_of_succ_le ht) ht')
      exact ⟨_, y, rej_step N2 N4 cb r c2 c4, iruns_seq xs q _ N4 o o Bad x y2 y
        (iruns_seq xs q _ 1 o E o x y2 y2 (iruns_seq xs q 1 N2 o (o + 1) E x _ y2 R1 R2) R3) R4⟩
    | inr ge =>
      have e3 : s = t0 := Nat.le_antisymm hs ge
      rw [← e3] at hn
      obtain ⟨N2, y2, c2, R2⟩ := hb s _ hsT i1 hn
      exact ⟨_, y2, rej_last N2 cb r c2, iruns_seq xs q 1 N2 o (o + 1) Bad x _ y2 R1 R2⟩

end

end Found.Pnp915

#print axioms Found.Pnp915.rej_last
#print axioms Found.Pnp915.rej_step
#print axioms Found.Pnp915.recloop_rej_cost
