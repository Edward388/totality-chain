/-
  ns/Kuhn20.lean — T37 goal NS-CN1c-3 (top face, downward map): a boundary door (b, m :: r, 0) of the cube
  {0, …, M}^(m+1) on the top face x_m = M (b_m + 1 = M) gives the configuration (b', r, j) of {0, …, M}^m with
  b = b' ++ [b_m], the face labelling ℓ'(v) = ℓ(v ++ [M]), and j the vertex carrying the label m; it is valid, a door
  for ℓ', and fixed by the switch sw (a fully labelled simplex of the face).
    add_rcancel, atN_ge, zero_blt, beq_ne      small facts
    cnt_tail, r_lt                              r is a permutation of 0, …, m − 1
    top_split                                   b = initL b ++ [c] with c + 1 = M, |initL b| = m
    face_labs                                   the facet labels of the door are the labels of (b', r) under ℓ'
    down                                        the statement above
  Lean 4 core plus ns/Kuhn12, ns/Kuhn15, ns/Kuhn17, ns/Kuhn18, ns/Kuhn19. Proofs by hand.
-/
import ns.Kuhn15
import ns.Kuhn17
import ns.Kuhn18
import ns.Kuhn19

namespace Kuhn20
open Kuhn3 Kuhn4 Kuhn5 Kuhn6 Kuhn7 Kuhn8 Kuhn9 Kuhn10 Kuhn15 Kuhn17 Kuhn18 Kuhn19

theorem add_rcancel : ∀ (c a b : Nat), a + c = b + c → a = b
  | 0, _, _, h => h
  | c + 1, a, b, h => add_rcancel c a b (Nat.succ.inj h)

theorem atN_ge : ∀ (l : List Nat) (q : Nat), l.length ≤ q → atN l q = 0
  | [], _, _ => rfl
  | _ :: _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: xs, q + 1, h => atN_ge xs q (Nat.le_of_succ_le_succ h)

theorem zero_blt (M : Nat) (b : List Nat) (h : ∀ q, Nat.blt (atN b q) M = true) : Nat.blt 0 M = true :=
  Nat.ble_eq_true_of_le (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) (Nat.le_of_ble_eq_true (h 0)))

theorem beq_ne (m k : Nat) (hk : k < m) : Nat.beq m k = false := by
  cases h : Nat.beq m k with
  | false => rfl
  | true =>
    have e := eq_of_beq m k h
    rw [e] at hk
    exact absurd hk (Nat.lt_irrefl k)

theorem cnt_tail (m : Nat) (r : List Nat) (hc : ∀ k, cnt k (m :: r) = cnt k (rngD (m + 1))) :
    ∀ k, cnt k r = cnt k (rngD m) := fun k => by
  apply add_rcancel (bk m k)
  rw [← Kuhn9.cnt_cons, ← Kuhn9.cnt_cons]
  exact hc k

theorem r_lt (m : Nat) (r : List Nat) (hc : ∀ k, cnt k (m :: r) = cnt k (rngD (m + 1))) : AllLt m r :=
  allLt_of_cnt m r (fun k hk => (cnt_tail m r hc k).trans (cnt_rngD_ge k m hk))

/-- **The base of a top-face door.** -/
theorem top_split (M m : Nat) (b : List Nat) (hb : b.length = m + 1) (hM : ∀ q, Nat.blt (atN b q) M = true)
    (ht : Nat.blt (atN b m + 1) M = false) :
    initL b ++ [lastL b] = b ∧ lastL b + 1 = M ∧ (initL b).length = m := by
  have hp : 0 < b.length := by rw [hb]; exact Nat.succ_pos m
  refine ⟨snoc_init b hp, ?_, Nat.succ.inj ((len_init b hp).trans hb)⟩
  rw [Kuhn19.last_at m b hb]
  exact top_coord M (atN b m) (hM m) ht

/-- **The facet labels of a top-face door.** -/
theorem face_labs (M m : Nat) (ℓ : List Nat → Nat) (b r : List Nat) (hb : b.length = m + 1)
    (hM : ∀ q, Nat.blt (atN b q) M = true) (ht : Nat.blt (atN b m + 1) M = false) (hr : AllLt m r) (j : Nat) :
    eraseN (labsOf ℓ (b, m :: r, 0)) 0 = labsOf (fun v => ℓ (v ++ [M])) (initL b, r, j) := by
  obtain ⟨hs, hc, hl⟩ := top_split M m b hb hM ht
  have hr' : AllLt (initL b).length r := by rw [hl]; exact hr
  have t := labs_top ℓ (lastL b) (initL b) r hr' j
  rw [hc, hs, hl] at t
  exact t

/-- The labels of the face simplex (initL b, r) under ℓ' = ℓ(· ++ [M]). -/
def faceL (M : Nat) (ℓ : List Nat → Nat) (b r : List Nat) : List Nat := labsOf (fun v => ℓ (v ++ [M])) (initL b, r, 0)

/-- **The downward map**: a top-face boundary door gives a fully labelled simplex of the face. -/
theorem down (M m : Nat) (ℓ : List Nat → Nat) (b r : List Nat) (hv : Valid M (m + 1) (b, m :: r, 0))
    (ht : Nat.blt (atN b m + 1) M = false) (hd : isDoor (m + 1) ℓ (b, m :: r, 0)) :
    Valid M m (initL b, r, topI m (faceL M ℓ b r))
    ∧ isDoor m (fun v => ℓ (v ++ [M])) (initL b, r, topI m (faceL M ℓ b r))
    ∧ sw (fun v => ℓ (v ++ [M])) (initL b, r, topI m (faceL M ℓ b r)) = (initL b, r, topI m (faceL M ℓ b r)) := by
  have hb : b.length = m + 1 := hv.1
  have hr := r_lt m r hv.2.2.1
  have hf : eraseN (labsOf ℓ (b, m :: r, 0)) 0 = faceL M ℓ b r := face_labs M m ℓ b r hb hv.2.1 ht hr 0
  have hL : ∀ k, k < m + 1 → cnt k (faceL M ℓ b r) = 1 := fun k hk => by
    rw [← hf]
    exact hd k hk
  have hrl : r.length = m := Nat.succ.inj hv.2.2.2.1
  have hlen : (faceL M ℓ b r).length = m + 1 := by
    have e : (faceL M ℓ b r).length = r.length + 1 := labs_len (fun v => ℓ (v ++ [M])) (initL b) r 0
    rw [e, hrl]
  obtain ⟨hjl, hjm⟩ := Kuhn19.topI_spec m (faceL M ℓ b r) (hL m (Nat.lt_succ_self m))
  obtain ⟨hs, _, hl⟩ := top_split M m b hb hv.2.1 ht
  refine ⟨⟨hl, ?_, cnt_tail m r hv.2.2.1, hrl, ?_⟩, ?_, ?_⟩
  · intro q
    cases Nat.lt_or_ge q m with
    | inl hq =>
      have e : atN b q = atN (initL b) q := by
        have e0 := at_snoc (lastL b) (initL b) q (by rw [hl]; exact hq)
        rw [hs] at e0
        exact e0
      rw [← e]
      exact hv.2.1 q
    | inr hq =>
      rw [atN_ge (initL b) q (by rw [hl]; exact hq)]
      exact zero_blt M b hv.2.1
  · show topI m (faceL M ℓ b r) ≤ m
    rw [hlen] at hjl
    exact Nat.le_of_lt_succ hjl
  · intro k hk
    show cnt k (eraseN (faceL M ℓ b r) (topI m (faceL M ℓ b r))) = 1
    have e := cnt_erase k (faceL M ℓ b r) (topI m (faceL M ℓ b r)) hjl
    rw [hjm, beq_ne m k hk, hL k (Nat.le_succ_of_le hk)] at e
    exact e
  · obtain ⟨j0, hj0, _, _⟩ := Kuhn19.idx_one m (faceL M ℓ b r) (hL m (Nat.lt_succ_self m))
    have hi : idxA (atN (faceL M ℓ b r) (topI m (faceL M ℓ b r))) (faceL M ℓ b r) 0 = [j0] := by
      rw [hjm]
      exact hj0
    show (initL b, r, findOther (faceL M ℓ b r) (topI m (faceL M ℓ b r))) = (initL b, r, topI m (faceL M ℓ b r))
    rw [Kuhn12.one_key (faceL M ℓ b r) (topI m (faceL M ℓ b r)) [j0] hi rfl]

end Kuhn20

#print axioms Kuhn20.add_rcancel
#print axioms Kuhn20.atN_ge
#print axioms Kuhn20.zero_blt
#print axioms Kuhn20.beq_ne
#print axioms Kuhn20.cnt_tail
#print axioms Kuhn20.r_lt
#print axioms Kuhn20.top_split
#print axioms Kuhn20.face_labs
#print axioms Kuhn20.faceL
#print axioms Kuhn20.down
