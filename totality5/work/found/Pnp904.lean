/-
  T330 piece 904. found/Pnp904 -- a loop over records with any checked block (route (a)-2, route
  R1: the record loop of Pnp885 with its body abstracted; the register passes for passE are such
  loops with the replay blocks of Pnp900 and Pnp901 as bodies).

  RecLoop: a pop of the counter K at o (empty goes to Done, a one to o + 1), the body from o + 1
  to E, a jump back to o at E. The body is given by an invariant Inv t x and a good-step predicate
  G t: from Inv t x with G t it reaches E with Inv (t + 1) and K kept; without G t it reaches Bad.
  Inv ignores K. If K holds r ones with s + r = T, Inv s x, and G t for all s <= t < T, the loop
  reaches Done with Inv T (recloop_acc); if t0 with s <= t0 < T fails G and all of s <= t < t0
  satisfy it, the loop reaches Bad (recloop_rej).
    * RecLoop; pop_one, recloop_acc, recloop_rej.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp885

namespace Found.Pnp904

open Found.Pnp20 (upd upd_same upd_other)
open Found.Pnp774 (IIns inthI)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_pop_nil irun1_pop_cons irun1_jmp)
open Found.Pnp810 (trs)

structure RecLoop (q : List IIns) (o K Done E : Nat) : Prop where
  pk : inthI q o = some (.base (.pop K Done (o + 1) (o + 1)))
  jb : inthI q E = some (.base (.jmp o))

section
variable (xs : List (List Bool)) (q : List IIns) (o K Done E Bad T : Nat)
  (Inv : Nat -> (Nat -> List Bool) -> Prop) (G : Nat -> Prop)
  (hK : forall t x x', Inv t x -> (forall i, Nat.beq i K = false -> x' i = x i) -> Inv t x')
  (hg : forall t x, t < T -> Inv t x -> G t ->
    Exists fun N => Exists fun y => IRuns xs q N (o + 1) x E y /\ Inv (t + 1) y /\ y K = x K)
  (hb : forall t x, t < T -> Inv t x -> (G t -> False) ->
    Exists fun N => Exists fun y => IRuns xs q N (o + 1) x Bad y)

theorem pop_one (h : RecLoop q o K Done E) (r : Nat) (x : Nat -> List Bool) (hx : x K = trs (r + 1)) :
    IRuns xs q 1 o x (o + 1) (upd x K (trs r)) :=
  irun1_pop_cons xs q o K Done (o + 1) (o + 1) h.pk x true (trs r) hx

include hK hg in
theorem recloop_acc (h : RecLoop q o K Done E) :
    forall (r s : Nat) (x : Nat -> List Bool), s + r = T -> Inv s x -> x K = trs r ->
      (forall t, s <= t -> t < T -> G t) ->
      Exists fun N => Exists fun y => IRuns xs q N o x Done y /\ Inv T y
  | 0, s, x, e, hi, hx, _ => ⟨1, x, irun1_pop_nil xs q o K Done (o + 1) (o + 1) h.pk x hx, by
      have e2 : s = T := e
      rw [← e2]; exact hi⟩
  | r + 1, s, x, e, hi, hx, hG => by
    have hs : s < T := Found.Pnp885.lt_of_add s r T e
    have R1 := pop_one xs q o K Done E h r x hx
    have i1 : Inv s (upd x K (trs r)) := hK s x _ hi (fun i hi' => upd_other x K i _ hi')
    obtain ⟨N2, y2, R2, i2, k2⟩ := hg s _ hs i1 (hG s (Nat.le_refl s) hs)
    have R3 := irun1_jmp xs q E o h.jb y2
    have k3 : y2 K = trs r := by rw [k2, upd_same]
    obtain ⟨N4, y, R4, i4⟩ := recloop_acc h r (s + 1) y2 (by rw [← e]; exact Found.Pnp885.ar_shift s r) i2 k3
      (fun t ht ht' => hG t (Nat.le_of_succ_le ht) ht')
    exact ⟨_, y, iruns_seq xs q _ N4 o o Done x y2 y
      (iruns_seq xs q _ 1 o E o x y2 y2 (iruns_seq xs q 1 N2 o (o + 1) E x _ y2 R1 R2) R3) R4, i4⟩

include hK hg hb in
theorem recloop_rej (h : RecLoop q o K Done E) (t0 : Nat) (ht0 : t0 < T) (hn : G t0 -> False) :
    forall (r s : Nat) (x : Nat -> List Bool), s + r = T -> s <= t0 -> Inv s x -> x K = trs r ->
      (forall t, s <= t -> t < t0 -> G t) ->
      Exists fun N => Exists fun y => IRuns xs q N o x Bad y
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
      obtain ⟨N2, y2, R2, i2, k2⟩ := hg s _ hsT i1 (hG s (Nat.le_refl s) lt)
      have R3 := irun1_jmp xs q E o h.jb y2
      have k3 : y2 K = trs r := by rw [k2, upd_same]
      obtain ⟨N4, y, R4⟩ := recloop_rej h t0 ht0 hn r (s + 1) y2 (by rw [← e]; exact Found.Pnp885.ar_shift s r) lt i2 k3
        (fun t ht ht' => hG t (Nat.le_of_succ_le ht) ht')
      exact ⟨_, y, iruns_seq xs q _ N4 o o Bad x y2 y
        (iruns_seq xs q _ 1 o E o x y2 y2 (iruns_seq xs q 1 N2 o (o + 1) E x _ y2 R1 R2) R3) R4⟩
    | inr ge =>
      have e3 : s = t0 := Nat.le_antisymm hs ge
      rw [← e3] at hn
      obtain ⟨N2, y2, R2⟩ := hb s _ hsT i1 hn
      exact ⟨_, y2, iruns_seq xs q 1 N2 o (o + 1) Bad x _ y2 R1 R2⟩

end

end Found.Pnp904

#print axioms Found.Pnp904.pop_one
#print axioms Found.Pnp904.recloop_acc
#print axioms Found.Pnp904.recloop_rej
