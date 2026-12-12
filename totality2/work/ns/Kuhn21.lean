/-
  ns/Kuhn21.lean — T37 goal NS-CN1c-3 (top face, upward map): a fully labelled simplex (b', r, j) of the face
  {0, …, c+1}^m for the face labelling ℓ'(v) = ℓ(v ++ [c+1]) (a door fixed by the switch sw, labels ≤ m) gives the
  configuration (b' ++ [c], m :: r, 0) of {0, …, c+1}^(m+1): valid, a door for ℓ, fixed by the facet-neighbour map nb
  (a boundary door on the top face x_m = c + 1), and the downward map of ns/Kuhn20 sends it back to (b', r, j).
    vl_len'        vertices of (b, r) have the length of b
    lab_le         the switched vertex carries a label ≤ m (Sperner S1 on the face)
    lab_top        … in fact the label m (sw fixed, ns/Kuhn12.sw_fix_iff)
    cnt_full       every label k ≤ m appears once among the m + 1 vertices
    up             the statement above
  Lean 4 core plus ns/Kuhn20. Proofs by hand.
-/
import ns.Kuhn20

namespace Kuhn21
open Kuhn3 Kuhn4 Kuhn5 Kuhn6 Kuhn7 Kuhn8 Kuhn9 Kuhn10 Kuhn15 Kuhn17 Kuhn18 Kuhn19 Kuhn20

theorem vl_len' : ∀ (r b v : List Nat), v ∈ vl b r → v.length = b.length
  | [], b, v, h => by
    cases h with
    | head => rfl
    | tail _ h' => exact nomatch h'
  | p :: r, b, v, h => by
    cases h with
    | head => rfl
    | tail _ h' => exact (vl_len' r (incAt b p) v h').trans (len_inc b p)

theorem blt_self' : ∀ n : Nat, Nat.blt n n = false
  | 0 => rfl
  | n + 1 => blt_self' n

/-- **The switched vertex carries a label ≤ m.** -/
theorem lab_le (m : Nat) (ℓ' : List Nat → Nat) (b r : List Nat) (hb : b.length = m)
    (hS1 : ∀ v, v.length = m → ℓ' v ≤ m) (j : Nat) (hj : j < (labsOf ℓ' (b, r, j)).length) :
    atN (labsOf ℓ' (b, r, j)) j ≤ m := by
  have hc := Kuhn12.cnt_at (labsOf ℓ' (b, r, j)) j hj
  have hpos : 0 < cnt (atN (labsOf ℓ' (b, r, j)) j) ((vl b r).map ℓ') := by
    show 0 < cnt (atN (labsOf ℓ' (b, r, j)) j) (labsOf ℓ' (b, r, j))
    rw [hc]
    exact Nat.succ_pos _
  obtain ⟨v, hv, hl⟩ := Kuhn16.map_cnt_mem ℓ' _ (vl b r) hpos
  rw [← hl]
  exact hS1 v ((vl_len' r b v hv).trans hb)

/-- **Every label k ≤ m appears once.** -/
theorem cnt_full (m : Nat) (L : List Nat) (j : Nat) (hj : j < L.length) (hl : L.length = m + 1)
    (hd : Door m L j) (hm : atN L j = m) : ∀ k, k < m + 1 → cnt k L = 1 := by
  intro k hk
  have e := cnt_erase k L j hj
  cases Nat.lt_or_ge k m with
  | inl hlt =>
    rw [hm, beq_ne m k hlt, hd k hlt] at e
    exact e.symm
  | inr hge =>
    have ekm : k = m := Nat.le_antisymm (Nat.le_of_lt_succ hk) hge
    rw [ekm]
    rw [ekm, hm, beq_self m] at e
    have hel : (eraseN L j).length = m := Nat.succ.inj ((Kuhn12.len_erase L j hj).trans hl)
    rw [Kuhn12.door_no_n m (eraseN L j) hel hd] at e
    exact e.symm

/-- **The upward map**: a fully labelled simplex of the top face gives a boundary door. -/
theorem up (c m : Nat) (ℓ : List Nat → Nat) (b r : List Nat) (j : Nat) (hv : Valid (c + 1) m (b, r, j))
    (hS1 : ∀ v, v.length = m → ℓ (v ++ [c + 1]) ≤ m)
    (hd : isDoor m (fun v => ℓ (v ++ [c + 1])) (b, r, j))
    (hs : sw (fun v => ℓ (v ++ [c + 1])) (b, r, j) = (b, r, j)) :
    Valid (c + 1) (m + 1) (b ++ [c], m :: r, 0) ∧ isDoor (m + 1) ℓ (b ++ [c], m :: r, 0)
    ∧ nb (c + 1) (b ++ [c], m :: r, 0) = (b ++ [c], m :: r, 0)
    ∧ initL (b ++ [c]) = b ∧ topI m (faceL (c + 1) ℓ (b ++ [c]) r) = j := by
  have hb : b.length = m := hv.1
  have hrl : r.length = m := hv.2.2.2.1
  have hL : (labsOf (fun v => ℓ (v ++ [c + 1])) (b, r, j)).length = m + 1 := by
    rw [labs_len, hrl]
  have hj : j < (labsOf (fun v => ℓ (v ++ [c + 1])) (b, r, j)).length := by
    rw [hL]
    exact Nat.lt_succ_of_le hv.2.2.2.2
  have hle := lab_le m (fun v => ℓ (v ++ [c + 1])) b r hb hS1 j hj
  have hfix : findOther (labsOf (fun v => ℓ (v ++ [c + 1])) (b, r, j)) j = j := congrArg (fun z => z.2.2) hs
  have hm : atN (labsOf (fun v => ℓ (v ++ [c + 1])) (b, r, j)) j = m :=
    (Kuhn12.sw_fix_iff m _ j hj hL hd hle).1 hfix
  have hcnt := cnt_full m _ j hj hL hd hm
  have hat : atN (b ++ [c]) m = c := by
    rw [← hb]
    exact at_snoc_len c b
  have hr : AllLt m r := allLt_of_cnt m r (fun k hk => (hv.2.2.1 k).trans (cnt_rngD_ge k m hk))
  have hM : ∀ q, Nat.blt (atN (b ++ [c]) q) (c + 1) = true := fun q => by
    cases Nat.lt_or_ge q m with
    | inl hq =>
      rw [at_snoc c b q (by rw [hb]; exact hq)]
      exact hv.2.1 q
    | inr hq =>
      cases Nat.lt_or_ge m q with
      | inl hq' =>
        rw [atN_ge (b ++ [c]) q (by rw [len_snoc', hb]; exact hq')]
        exact Nat.ble_eq_true_of_le (Nat.succ_le_succ (Nat.zero_le c))
      | inr hq' =>
        have e : q = m := Nat.le_antisymm hq' hq
        rw [e, hat]
        exact Nat.ble_eq_true_of_le (Nat.le_refl (c + 1))
  have ht : Nat.blt (atN (b ++ [c]) m + 1) (c + 1) = false := by
    rw [hat]
    exact blt_self' (c + 1)
  have hbl : (b ++ [c]).length = m + 1 := by rw [len_snoc', hb]
  have hface := face_labs (c + 1) m ℓ (b ++ [c]) r hbl hM ht hr j
  rw [init_snoc c b] at hface
  refine ⟨⟨hbl, hM, ?_, congrArg Nat.succ hrl, Nat.zero_le _⟩, ?_, ?_, init_snoc c b, ?_⟩
  · intro k
    show cnt k (m :: r) = cnt k (m :: rngD m)
    rw [Kuhn9.cnt_cons, Kuhn9.cnt_cons, hv.2.2.1 k]
  · intro k hk
    show cnt k (eraseN (labsOf ℓ (b ++ [c], m :: r, 0)) 0) = 1
    rw [hface]
    exact hcnt k hk
  · show (match Nat.blt (atN (b ++ [c]) m + 1) (c + 1) with
      | true => (incAt (b ++ [c]) m, r ++ [m], r.length + 1)
      | false => (b ++ [c], m :: r, 0)) = (b ++ [c], m :: r, 0)
    rw [ht]
  · have e : faceL (c + 1) ℓ (b ++ [c]) r = labsOf (fun v => ℓ (v ++ [c + 1])) (b, r, j) := by
      show labsOf (fun v => ℓ (v ++ [c + 1])) (initL (b ++ [c]), r, 0) = labsOf (fun v => ℓ (v ++ [c + 1])) (b, r, j)
      rw [init_snoc c b]
      rfl
    rw [e]
    exact (topI_uniq m _ (hcnt m (Nat.lt_succ_self m)) j hj hm).symm

end Kuhn21

#print axioms Kuhn21.vl_len'
#print axioms Kuhn21.blt_self'
#print axioms Kuhn21.lab_le
#print axioms Kuhn21.cnt_full
#print axioms Kuhn21.up
