/-
  T330 piece 1130. found/Pnp1130 -- a record loop with a carried potential (route (a)-2, PNP_MAP
  note 91 (iv): when the body pays N + Phi y <= cb + Phi x, the potential Phi (for instance six
  times the ones of a binary position counter, Pnp819) telescopes over the records, so the loop
  costs T (cb + 2) + 1 + Phi x0 instead of T times a per-record bound that contains the counter
  length; the rejecting run costs at most the same).

  sum_step, rej_stepP, last_stepP; recloop_costP, recloop_rejP, recloop_specBP.
    * sum_step, rej_stepP, last_stepP, recloop_costP, recloop_rejP, recloop_specBP.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1012

namespace Found.Pnp1130

open Found.Pnp20 (upd upd_same upd_other)
open Found.Pnp774 (IIns)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_pop_nil irun1_jmp)
open Found.Pnp810 (trs)
open Found.Pnp904 (RecLoop pop_one)
open Found.Pnp1011 (StageSpecB)

theorem sum_step (N2 N4 cb r P1 P2 P3 : Nat) (h2 : N2 + P2 <= cb + P1) (h4 : N4 + P3 <= r * (cb + 2) + 1 + P2) :
    1 + N2 + 1 + N4 + P3 <= (r + 1) * (cb + 2) + 1 + P1 := by
  have S := Nat.add_le_add_right (Nat.add_le_add h2 h4) 2
  have e1 : N2 + P2 + (N4 + P3) + 2 = (1 + N2 + 1 + N4 + P3) + P2 := by lib_nat
  have e2 : cb + P1 + (r * (cb + 2) + 1 + P2) + 2 = ((r + 1) * (cb + 2) + 1 + P1) + P2 := by lib_nat
  rw [e1, e2] at S
  exact Found.Owf117.cancel_r _ _ _ S

theorem rej_stepP (N2 N4 cb r P1 P2 : Nat) (h2 : N2 + P2 <= cb + P1) (h4 : N4 <= r * (cb + 2) + 1 + P2) :
    1 + N2 + 1 + N4 <= (r + 1) * (cb + 2) + 1 + P1 := by
  have S := Nat.add_le_add_right (Nat.add_le_add h2 h4) 2
  have e1 : N2 + P2 + N4 + 2 = (1 + N2 + 1 + N4) + P2 := by lib_nat
  have e2 : cb + P1 + (r * (cb + 2) + 1 + P2) + 2 = ((r + 1) * (cb + 2) + 1 + P1) + P2 := by lib_nat
  rw [e1, e2] at S
  exact Found.Owf117.cancel_r _ _ _ S

theorem last_stepP (N2 cb r P1 : Nat) (h2 : N2 <= cb + P1) : 1 + N2 <= (r + 1) * (cb + 2) + 1 + P1 := by
  have e : (r + 1) * (cb + 2) + 1 + P1 = 1 + (cb + P1) + (r * (cb + 2) + 2) := by lib_nat
  rw [e]
  exact Nat.le_trans (Nat.add_le_add_left h2 1) (Nat.le_add_right _ _)

section
variable (xs : List (List Bool)) (q : List IIns) (o K Done E Bad T cb : Nat)
  (Inv : Nat -> (Nat -> List Bool) -> Prop) (G : Nat -> Prop) (Phi : (Nat -> List Bool) -> Nat)
  (hK : forall t x x', Inv t x -> (forall i, Nat.beq i K = false -> x' i = x i) -> Inv t x')
  (hPK : forall x x', (forall i, Nat.beq i K = false -> x' i = x i) -> Phi x' = Phi x)
  (hg : forall t x, t < T -> Inv t x -> G t ->
    Exists fun N => Exists fun y => N + Phi y <= cb + Phi x /\ IRuns xs q N (o + 1) x E y /\ Inv (t + 1) y /\ y K = x K)
  (hb : forall t x, t < T -> Inv t x -> (G t -> False) ->
    Exists fun N => Exists fun y => N <= cb + Phi x /\ IRuns xs q N (o + 1) x Bad y)

include hK hPK hg in
theorem recloop_costP (h : RecLoop q o K Done E) :
    forall (r s : Nat) (x : Nat -> List Bool), s + r = T -> Inv s x -> x K = trs r ->
      (forall t, s <= t -> t < T -> G t) ->
      Exists fun N => Exists fun y => N + Phi y <= r * (cb + 2) + 1 + Phi x /\ IRuns xs q N o x Done y /\ Inv T y
  | 0, s, x, e, hi, hx, _ => ⟨1, x, by
      show 1 + Phi x <= 0 * (cb + 2) + 1 + Phi x
      rw [Nat.zero_mul, Nat.zero_add]; exact Nat.le_refl _,
      irun1_pop_nil xs q o K Done (o + 1) (o + 1) h.pk x hx, by
      have e2 : s = T := e
      rw [← e2]; exact hi⟩
  | r + 1, s, x, e, hi, hx, hG => by
    have hs : s < T := Found.Pnp885.lt_of_add s r T e
    have R1 := pop_one xs q o K Done E h r x hx
    have i1 : Inv s (upd x K (trs r)) := hK s x _ hi (fun i hi' => upd_other x K i _ hi')
    have p1 : Phi (upd x K (trs r)) = Phi x := hPK x _ (fun i hi' => upd_other x K i _ hi')
    obtain ⟨N2, y2, c2, R2, i2, k2⟩ := hg s _ hs i1 (hG s (Nat.le_refl s) hs)
    rw [p1] at c2
    have R3 := irun1_jmp xs q E o h.jb y2
    have k3 : y2 K = trs r := by rw [k2, upd_same]
    obtain ⟨N4, y, c4, R4, i4⟩ := recloop_costP h r (s + 1) y2 (by rw [← e]; exact Found.Pnp885.ar_shift s r) i2 k3
      (fun t ht ht' => hG t (Nat.le_of_succ_le ht) ht')
    exact ⟨_, y, sum_step N2 N4 cb r (Phi x) (Phi y2) (Phi y) c2 c4, iruns_seq xs q _ N4 o o Done x y2 y
      (iruns_seq xs q _ 1 o E o x y2 y2 (iruns_seq xs q 1 N2 o (o + 1) E x _ y2 R1 R2) R3) R4, i4⟩

include hK hPK hg hb in
theorem recloop_rejP (h : RecLoop q o K Done E) (t0 : Nat) (ht0 : t0 < T) (hn : G t0 -> False) :
    forall (r s : Nat) (x : Nat -> List Bool), s + r = T -> s <= t0 -> Inv s x -> x K = trs r ->
      (forall t, s <= t -> t < t0 -> G t) ->
      Exists fun N => Exists fun y => N <= r * (cb + 2) + 1 + Phi x /\ IRuns xs q N o x Bad y
  | 0, s, _, e, hs, _, _, _ => by
    have e2 : s = T := e
    rw [e2] at hs
    exact absurd (Nat.lt_of_le_of_lt hs ht0) (Nat.lt_irrefl T)
  | r + 1, s, x, e, hs, hi, hx, hG => by
    have hsT : s < T := Found.Pnp885.lt_of_add s r T e
    have R1 := pop_one xs q o K Done E h r x hx
    have i1 : Inv s (upd x K (trs r)) := hK s x _ hi (fun i hi' => upd_other x K i _ hi')
    have p1 : Phi (upd x K (trs r)) = Phi x := hPK x _ (fun i hi' => upd_other x K i _ hi')
    cases Nat.lt_or_ge s t0 with
    | inl lt =>
      obtain ⟨N2, y2, c2, R2, i2, k2⟩ := hg s _ hsT i1 (hG s (Nat.le_refl s) lt)
      rw [p1] at c2
      have R3 := irun1_jmp xs q E o h.jb y2
      have k3 : y2 K = trs r := by rw [k2, upd_same]
      obtain ⟨N4, y, c4, R4⟩ := recloop_rejP h t0 ht0 hn r (s + 1) y2 (by rw [← e]; exact Found.Pnp885.ar_shift s r) lt
        i2 k3 (fun t ht ht' => hG t (Nat.le_of_succ_le ht) ht')
      exact ⟨_, y, rej_stepP N2 N4 cb r (Phi x) (Phi y2) c2 c4, iruns_seq xs q _ N4 o o Bad x y2 y
        (iruns_seq xs q _ 1 o E o x y2 y2 (iruns_seq xs q 1 N2 o (o + 1) E x _ y2 R1 R2) R3) R4⟩
    | inr ge =>
      have e3 : s = t0 := Nat.le_antisymm hs ge
      rw [← e3] at hn
      obtain ⟨N2, y2, c2, R2⟩ := hb s _ hsT i1 hn
      rw [p1] at c2
      exact ⟨_, y2, last_stepP N2 cb r (Phi x) c2, iruns_seq xs q 1 N2 o (o + 1) Bad x _ y2 R1 R2⟩

include hK hPK hg hb in
theorem recloop_specBP (dG : forall t, G t \/ (G t -> False)) (h : RecLoop q o K Done E) (P0 : Nat) :
    StageSpecB xs q o Done Bad (fun x => (Inv 0 x /\ x K = trs T) /\ Phi x <= P0) (Inv T) (forall t, t < T -> G t)
      (T * (cb + 2) + 1 + P0) := by
  refine ⟨fun x hx hc => ?_, fun x hx hn => ?_⟩
  · obtain ⟨N, y, b, R, i⟩ := recloop_costP xs q o K Done E T cb Inv G Phi hK hPK hg h T 0 x
      (Nat.zero_add T) hx.1.1 hx.1.2 (fun t _ ht => hc t ht)
    exact ⟨N, y, Nat.le_trans (Nat.le_trans (Nat.le_add_right N _) b) (Nat.add_le_add_left hx.2 _), R, i⟩
  · cases Found.Pnp967.all_or_first G dG T with
    | inl ha => exact absurd ha hn
    | inr hf =>
      obtain ⟨t0, ht0, hn0, hbef⟩ := hf
      obtain ⟨N, y, b, R⟩ := recloop_rejP xs q o K Done E Bad T cb Inv G Phi hK hPK hg hb h t0 ht0 hn0 T 0 x
        (Nat.zero_add T) (Nat.zero_le t0) hx.1.1 hx.1.2 (fun t _ ht => hbef t ht)
      exact ⟨N, y, Nat.le_trans b (Nat.add_le_add_left hx.2 _), R⟩

end

end Found.Pnp1130

#print axioms Found.Pnp1130.sum_step
#print axioms Found.Pnp1130.rej_stepP
#print axioms Found.Pnp1130.last_stepP
#print axioms Found.Pnp1130.recloop_costP
#print axioms Found.Pnp1130.recloop_rejP
#print axioms Found.Pnp1130.recloop_specBP
