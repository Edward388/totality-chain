/-
  T330 piece 377. found/Pnp377 -- a good restriction for a whole layer exists (route W,
  algorithmic side: fortieth piece toward satisfiability of bounded-depth circuits).

  If fewer entries of L pass g than L has, some entry fails g (exists_fail). With Pnp376: when
      M * (8 w l)^s < d^s        (l = k + s stars, n = l + d variables, M DNFs of width w),
  the bad restrictions are fewer than all cR n l of them (cR n l >= 1), so some restriction vector
  of length n with l stars leaves every DNF of the layer with a canonical tree of height below s
  (good_layer).
    * filt_len, exists_fail, cr_pos, lt_of_ble_false, good_layer.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp376

namespace Found.Pnp377

open Found.Pnp337 (DNF)
open Found.Pnp339 (vs ct)
open Found.Pnp340 (ht)
open Found.Pnp350 (Cst)
open Found.Pnp365 (get)
open Found.Pnp369 (VK cR len_vk vk_sound)
open Found.Pnp373 (filtB)
open Found.Pnp376 (anyD layer_switching)

theorem filt_len {α : Type} (g : α -> Bool) : forall L : List α, (filtB g L).length <= L.length
  | [] => Nat.le_refl 0
  | x :: L => by
    show (match g x with
      | true => x :: filtB g L
      | false => filtB g L).length <= L.length + 1
    cases g x
    · exact Nat.le_trans (filt_len g L) (Nat.le_succ _)
    · exact Nat.succ_le_succ (filt_len g L)

/-- If fewer entries pass g than there are entries, some entry fails g. -/
theorem exists_fail {α : Type} (g : α -> Bool) : forall L : List α, (filtB g L).length < L.length ->
    Exists fun x => x ∈ L /\ g x = false
  | [], h => absurd h (Nat.not_lt_zero _)
  | x :: L, h => by
    cases e : g x with
    | false => exact ⟨x, List.Mem.head L, e⟩
    | true =>
      have h' : (x :: filtB g L).length < L.length + 1 := by
        have h0 : (match g x with
          | true => x :: filtB g L
          | false => filtB g L).length < (x :: L).length := h
        rw [e] at h0; exact h0
      obtain ⟨y, hy, ey⟩ := exists_fail g L (Nat.lt_of_succ_lt_succ h')
      exact ⟨y, List.Mem.tail x hy, ey⟩

theorem cr_pos : forall n k : Nat, k <= n -> 1 <= cR n k
  | 0, 0, _ => Nat.le_refl 1
  | 0, _ + 1, h => absurd h (Nat.not_succ_le_zero _)
  | n + 1, 0, _ => Nat.le_trans (cr_pos n 0 (Nat.zero_le n)) (Nat.le_add_right _ _)
  | n + 1, k + 1, h => Nat.le_trans (cr_pos n k (Nat.le_of_succ_le_succ h)) (Nat.le_add_right _ _)

theorem lt_of_ble_false (s h : Nat) (e : Nat.ble s h = false) : h < s := by
  cases Nat.lt_or_ge h s with
  | inl hl => exact hl
  | inr hg => rw [Nat.ble_eq_true_of_le hg] at e; cases e

theorem any_false (s : Nat) (v : List (Option Bool)) : forall Ds : List DNF, anyD s v Ds = false ->
    forall D, D ∈ Ds -> ht (ct D (get v)) < s
  | [], _, _, h => nomatch h
  | D :: Ds, e, D', hD => by
    have e' : (Nat.ble s (ht (ct D (get v))) || anyD s v Ds) = false := e
    cases mem_cons_cases' hD with
    | inl ex => rw [ex]; exact lt_of_ble_false s _ (Found.Pnp351.or_false_l _ _ e')
    | inr h' => exact any_false s v Ds (Found.Pnp351.or_false_r _ _ e') D' h'
where
  mem_cons_cases' {D D' : DNF} {Ds : List DNF} (h : D' ∈ D :: Ds) : D' = D \/ D' ∈ Ds :=
    Found.Pnp115.mem_cons_cases h

/-- A restriction good for the whole layer exists when M (8 w l)^s < d^s. -/
theorem good_layer (Ds : List DNF) (k s d w : Nat)
    (hcst : forall D, D ∈ Ds -> forall t, t ∈ D -> Cst t)
    (hn : forall D, D ∈ Ds -> forall t, t ∈ D -> forall u, u ∈ vs t -> u < k + s + d)
    (hw : forall D, D ∈ Ds -> forall t, t ∈ D -> t.length <= w)
    (hsmall : Ds.length * (8 * w * (k + s)) ^ s < d ^ s) :
    Exists fun v : List (Option Bool) => v.length = k + s + d /\ v ∈ VK (k + s + d) (k + s) /\
      forall D, D ∈ Ds -> ht (ct D (get v)) < s := by
  have hl := layer_switching Ds k s d w hcst hn hw
  have hc := cr_pos (k + s + d) (k + s) (Nat.le_add_right _ _)
  have hlt : (filtB (fun v => anyD s v Ds) (VK (k + s + d) (k + s))).length <
      (VK (k + s + d) (k + s)).length := by
    rw [len_vk]
    cases Nat.lt_or_ge (filtB (fun v => anyD s v Ds) (VK (k + s + d) (k + s))).length
      (cR (k + s + d) (k + s)) with
    | inl h => exact h
    | inr h =>
      -- cR * d^s <= #bad * d^s <= M cR (8wl)^s < cR d^s : impossible
      have h1 : cR (k + s + d) (k + s) * d ^ s <=
          Ds.length * (cR (k + s + d) (k + s) * (8 * w * (k + s)) ^ s) :=
        Nat.le_trans (Nat.mul_le_mul_right _ h) hl
      have e1 : Ds.length * (cR (k + s + d) (k + s) * (8 * w * (k + s)) ^ s) =
          cR (k + s + d) (k + s) * (Ds.length * (8 * w * (k + s)) ^ s) := by
        rw [← Found.Owf10.mul_assoc', Nat.mul_comm Ds.length, Found.Owf10.mul_assoc']
      rw [e1] at h1
      have h2 : cR (k + s + d) (k + s) * (Ds.length * (8 * w * (k + s)) ^ s) <
          cR (k + s + d) (k + s) * d ^ s := Nat.mul_lt_mul_of_pos_left hsmall hc
      exact absurd (Nat.lt_of_le_of_lt h1 h2) (Nat.lt_irrefl _)
  obtain ⟨v, hv, ev⟩ := exists_fail _ _ hlt
  exact ⟨v, (vk_sound _ _ v hv).1, hv, any_false s v Ds ev⟩

end Found.Pnp377

#print axioms Found.Pnp377.filt_len
#print axioms Found.Pnp377.exists_fail
#print axioms Found.Pnp377.cr_pos
#print axioms Found.Pnp377.lt_of_ble_false
#print axioms Found.Pnp377.any_false
#print axioms Found.Pnp377.good_layer
