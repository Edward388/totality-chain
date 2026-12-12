/-
  ns/Kuhn16.lean — T37 goal NS-CN1c-3 (no door on the bottom faces): if the labelling avoids the label q on the face
  x_q = 0 (Sperner condition S2), a valid configuration (b, ps, n) with last direction q and b_q = 0 is not a door:
  its facet is the vertex list of (b, initL ps), on which x_q = b_q = 0, so the label q is missing.
    coord_keep      a coordinate outside the directions is constant on the vertices
    cnt_pos_mem     cnt q l ≥ 1 for members, so cnt q l = 0 ⇒ q ∉ l
    last_not_init   the last entry of a permutation is not among the others
    map_cnt_mem     cnt q (L.map ℓ) = 1 ⇒ some v ∈ L has ℓ v = q
    no_bottom       the statement above
  Lean 4 core plus ns/Kuhn7, ns/Kuhn10. Proofs by hand.
-/
import ns.Kuhn7
import ns.Kuhn10

namespace Kuhn16
open Kuhn3 Kuhn5 Kuhn6 Kuhn7 Kuhn8 Kuhn9 Kuhn10

theorem bne_of_not_mem (q p : Nat) (r : List Nat) (h : ¬ q ∈ p :: r) : Nat.beq q p = false := by
  cases hb : Nat.beq q p with
  | false => rfl
  | true =>
    have e := eq_of_beq q p hb
    rw [e] at h
    exact absurd (List.Mem.head r) h

/-- **A coordinate outside the directions is constant on the vertices.** -/
theorem coord_keep (q : Nat) : ∀ (r b : List Nat), ¬ q ∈ r → ∀ v, v ∈ vl b r → atN v q = atN b q
  | [], b, _, v, hv => by
    cases hv with
    | head => rfl
    | tail _ h => exact nomatch h
  | p :: r, b, hq, v, hv => by
    have hne := bne_of_not_mem q p r hq
    have hq' : ¬ q ∈ r := fun h => hq (List.Mem.tail p h)
    cases hv with
    | head => rfl
    | tail _ h =>
      rw [coord_keep q r (incAt b p) hq' v h, at_inc_ne b p q hne]

theorem cnt_pos_mem (q : Nat) : ∀ l : List Nat, q ∈ l → 0 < cnt q l
  | [], h => nomatch h
  | x :: l, h => by
    rw [cnt_cons]
    cases h with
    | head =>
      unfold bk
      rw [beq_self]
      exact Nat.succ_pos _
    | tail _ h' => exact Nat.lt_of_lt_of_le (cnt_pos_mem q l h') (Nat.le_add_right _ _)

/-- **The last direction is not among the others.** -/
theorem last_not_init (n : Nat) (ps : List Nat) (hc : ∀ k, cnt k ps = cnt k (rngD n)) (hl : 0 < ps.length)
    (hq : lastL ps < n) : ¬ lastL ps ∈ initL ps := fun hm => by
  have h1 : cnt (lastL ps) (lastL ps :: initL ps) = cnt (lastL ps) ps := cnt_last_init _ ps hl
  rw [cnt_cons, hc, cnt_rngD_lt _ n hq] at h1
  unfold bk at h1
  rw [beq_self] at h1
  have h2 := cnt_pos_mem _ _ hm
  have h3 : cnt (lastL ps) (initL ps) = 0 := Nat.succ.inj h1
  rw [h3] at h2
  exact Nat.lt_irrefl 0 h2

/-- **A label counted once is carried by some vertex.** -/
theorem map_cnt_mem (ℓ : List Nat → Nat) (q : Nat) : ∀ L : List (List Nat), 0 < cnt q (L.map ℓ) → ∃ v, v ∈ L ∧ ℓ v = q
  | [], h => absurd h (Nat.lt_irrefl 0)
  | v :: L, h => by
    have h' : 0 < cnt q (L.map ℓ) + bk (ℓ v) q := by
      have e : cnt q ((v :: L).map ℓ) = cnt q (L.map ℓ) + bk (ℓ v) q := cnt_cons q (ℓ v) (L.map ℓ)
      rw [← e]
      exact h
    cases hb : Nat.beq (ℓ v) q with
    | true => exact ⟨v, List.Mem.head L, eq_of_beq _ _ hb⟩
    | false =>
      unfold bk at h'
      rw [hb] at h'
      obtain ⟨w, hw, e⟩ := map_cnt_mem ℓ q L h'
      exact ⟨w, List.Mem.tail v hw, e⟩

theorem lastL_mem : ∀ l : List Nat, 0 < l.length → lastL l ∈ l
  | [], h => absurd h (Nat.lt_irrefl 0)
  | [_], _ => List.Mem.head _
  | x :: y :: r, _ => List.Mem.tail x (lastL_mem (y :: r) (Nat.succ_pos _))

/-- Vertices of (b, r) have the length of b. -/
theorem vl_len_b : ∀ (r b v : List Nat), v ∈ vl b r → v.length = b.length
  | [], b, v, h => by
    cases h with
    | head => rfl
    | tail _ h' => exact nomatch h'
  | p :: r, b, v, h => by
    cases h with
    | head => rfl
    | tail _ h' => exact (vl_len_b r (incAt b p) v h').trans (len_inc b p)

/-- **No door on the bottom faces** (S2: x_q = 0 ⇒ label ≠ q). -/
theorem no_bottom (M n : Nat) (ℓ : List Nat → Nat) (hS2 : ∀ v q, v.length = n → q < n → atN v q = 0 → ℓ v ≠ q)
    (b ps : List Nat) (hv : Valid M n (b, ps, n)) (hn : 0 < n) (h0 : atN b (lastL ps) = 0) :
    ¬ isDoor n ℓ (b, ps, n) := fun hd => by
  have hl : 0 < ps.length := by rw [hv.2.2.2.1]; exact hn
  have hq : lastL ps < n := lt_of_cnt _ n (by
    rw [← hv.2.2.1]
    exact cnt_pos_mem _ ps (lastL_mem ps hl))
  have hfac : facet (b, ps, n) = vl b (initL ps) := by
    show eraseG (vl b ps) n = vl b (initL ps)
    have e1 : ps = initL ps ++ [lastL ps] := (snoc_init ps hl).symm
    have e2 : n = (initL ps).length + 1 := by rw [len_init ps hl, hv.2.2.2.1]
    rw [e2]
    rw [e1]
    rw [init_snoc]
    exact erase_snoc (lastL ps) (initL ps) b
  have hc := hd (lastL ps) hq
  have e := facet_labels ℓ (b, ps, n)
  have hc' : cnt (lastL ps) ((facet (b, ps, n)).map ℓ) = 1 := by
    rw [← e]
    exact hc
  rw [hfac] at hc'
  obtain ⟨v, hvm, hlv⟩ := map_cnt_mem ℓ (lastL ps) _ (by rw [hc']; exact Nat.succ_pos 0)
  have hk : atN v (lastL ps) = 0 := by
    rw [coord_keep (lastL ps) (initL ps) b (last_not_init n ps hv.2.2.1 hl hq) v hvm, h0]
  exact hS2 v (lastL ps) ((vl_len_b (initL ps) b v hvm).trans hv.1) hq hk hlv

end Kuhn16

#print axioms Kuhn16.bne_of_not_mem
#print axioms Kuhn16.coord_keep
#print axioms Kuhn16.cnt_pos_mem
#print axioms Kuhn16.last_not_init
#print axioms Kuhn16.map_cnt_mem
#print axioms Kuhn16.lastL_mem
#print axioms Kuhn16.vl_len_b
#print axioms Kuhn16.no_bottom
