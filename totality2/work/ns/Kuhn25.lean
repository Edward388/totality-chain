/-
  ns/Kuhn25.lean — T37 goal NS-CN1c-4 (all labels on a fully labelled simplex, and the approximate-zero simplex): a
  door of a valid configuration fixed by the switch carries every label 0, …, m on some vertex; with the labelling of
  ns/Kuhn24 this gives a Kuhn simplex of the grid {0, …, c+1}^m with, for every i < m, a vertex where D_i < 0 or
  v_i = c + 1, and a vertex where no D_i is negative.
    at_map_mem     an entry of L.map ℓ is ℓ of a member of L
    pos_of_erase   a count 1 after erasing gives a positive count before
    full_labels    every label k ≤ m sits on a vertex
    approx_simplex the simplex for the labelling of approximate zeros
  Lean 4 core plus ns/Kuhn12, ns/Kuhn16, ns/Kuhn23, ns/Kuhn24. Proofs by hand.
-/
import ns.Kuhn12
import ns.Kuhn16
import ns.Kuhn23
import ns.Kuhn24

namespace Kuhn25
open Kuhn3 Kuhn4 Kuhn5 Kuhn6 Kuhn7 Kuhn9 Kuhn10 Kuhn11 Kuhn12 Kuhn16 Kuhn18 Kuhn24

theorem at_map_mem (ℓ : List Nat → Nat) : ∀ (L : List (List Nat)) (i : Nat), i < L.length →
    ∃ v, v ∈ L ∧ atN (L.map ℓ) i = ℓ v
  | [], _, h => absurd h (Nat.not_succ_le_zero _)
  | v :: _, 0, _ => ⟨v, List.Mem.head _, rfl⟩
  | w :: L, i + 1, h => by
    obtain ⟨v, hv, e⟩ := at_map_mem ℓ L i (Nat.le_of_succ_le_succ h)
    exact ⟨v, List.Mem.tail w hv, e⟩

theorem pos_of_erase (k : Nat) (l : List Nat) (i : Nat) (hi : i < l.length) (h : cnt k (eraseN l i) = 1) :
    0 < cnt k l := by
  have e := cnt_erase k l i hi
  rw [h] at e
  rw [← e]
  exact Nat.lt_of_lt_of_le (Nat.zero_lt_one) (Nat.le_add_right 1 _)

/-- **A fully labelled simplex carries every label 0, …, m.** -/
theorem full_labels (M m : Nat) (ℓ : List Nat → Nat) (hS1 : ∀ v, v.length = m → ℓ v ≤ m)
    (b ps : List Nat) (i : Nat) (hv : Valid M m (b, ps, i)) (hd : isDoor m ℓ (b, ps, i)) (hf : sw ℓ (b, ps, i) = (b, ps, i)) :
    ∀ k, k ≤ m → ∃ v, v ∈ vl b ps ∧ ℓ v = k := by
  have hpl : ps.length = m := hv.2.2.2.1
  have hl : (labsOf ℓ (b, ps, i)).length = m + 1 := by rw [labs_len, hpl]
  have hi : i < (labsOf ℓ (b, ps, i)).length := by
    rw [hl]
    exact Nat.lt_succ_of_le hv.2.2.2.2
  have hd' : Door m (labsOf ℓ (b, ps, i)) i := hd
  intro k hk
  cases Nat.lt_or_ge k m with
  | inl h =>
    have hp := pos_of_erase k _ i hi (hd' k h)
    exact map_cnt_mem ℓ k (vl b ps) hp
  | inr h =>
    have ek : k = m := Nat.le_antisymm hk h
    have hfo : findOther (labsOf ℓ (b, ps, i)) i = i := congrArg (fun y => y.2.2) hf
    have hil : i < (vl b ps).length := by
      rw [vl_len, hpl]
      exact Nat.lt_succ_of_le hv.2.2.2.2
    obtain ⟨v, hvm, e⟩ := at_map_mem ℓ (vl b ps) i hil
    have e' : atN (labsOf ℓ (b, ps, i)) i = ℓ v := e
    have hle : atN (labsOf ℓ (b, ps, i)) i ≤ m := by
      rw [e']
      exact hS1 v ((vl_len_b ps b v hvm).trans hv.1)
    have hm := (sw_fix_iff m _ i hi hl hd' hle).mp hfo
    rw [e'] at hm
    exact ⟨v, hvm, hm.trans ek.symm⟩

/-- **The approximate-zero simplex**: for a sign test neg that is false on the bottom faces, some valid Kuhn simplex
of {0, …, c+1}^m has, for every i < m, a vertex with D_i < 0 or v_i = c + 1, and a vertex where neg is false at
every i < m. -/
theorem approx_simplex (dec : DecidableEq Cfg) (c m : Nat) (neg : List Nat → Nat → Bool)
    (hbot : ∀ v q, atN v q = 0 → neg v q = false) :
    ∃ b ps i, Valid (c + 1) m (b, ps, i) ∧
      (∀ q, q < m → ∃ v, v ∈ vl b ps ∧ (neg v q = true ∨ atN v q = c + 1)) ∧
      (∃ v, v ∈ vl b ps ∧ ∀ q, q < m → neg v q = false) := by
  have hS := lab_sperner (c + 1) m (Nat.succ_pos c) neg hbot
  obtain ⟨⟨b, ps, i⟩, hv, hd, hf⟩ := Kuhn23.sperner dec c m (lab (c + 1) m neg) hS
  have hfull := full_labels (c + 1) m (lab (c + 1) m neg) hS.1 b ps i hv hd hf
  refine ⟨b, ps, i, hv, ?_, ?_⟩
  · intro q hq
    obtain ⟨v, hvm, e⟩ := hfull q (Nat.le_of_lt hq)
    exact ⟨v, hvm, lab_lt (c + 1) m neg v q e hq⟩
  · obtain ⟨v, hvm, e⟩ := hfull m (Nat.le_refl m)
    exact ⟨v, hvm, lab_n (c + 1) m neg v e⟩

end Kuhn25

#print axioms Kuhn25.at_map_mem
#print axioms Kuhn25.pos_of_erase
#print axioms Kuhn25.full_labels
#print axioms Kuhn25.approx_simplex
