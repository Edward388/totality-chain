/-
  ns/Kuhn27.lean — T37 goal NS-CN1c-5 (a vertex with a small displacement): let D v q ∈ ℚ be the displacement of a
  self map of the grid box {0, …, c+1}^m at the grid point v, with a sign test neg (neg v q true ⇒ D v q ≤ 0,
  false ⇒ D v q ≥ 0), neg false on the bottom faces, D v q ≤ 0 on the top faces v_q = c + 1, and D changing by at
  most L between grid points at distance ≤ 1 in every coordinate. Then some vertex w has 0 ≤ D w q ≤ L for all
  q < m (ns/Kuhn25.approx_simplex and ns/Kuhn26.vert_close).
    blt_of_lt     q < m ⇒ Nat.blt q m
    small_disp    the statement
  Lean 4 core plus ns/Kuhn25, ns/Kuhn26, lib/RatField. Proofs by hand.
-/
import ns.Kuhn25
import ns.Kuhn26
import ns.Kuhn17
import lib.RatField

namespace Kuhn27
open Kuhn3 Kuhn5 Kuhn6 Kuhn7 Kuhn9 Kuhn10 Kuhn25 Kuhn26 LibRat LibRing

theorem blt_of_lt : ∀ q m : Nat, q < m → Nat.blt q m = true
  | _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | 0, _ + 1, _ => rfl
  | q + 1, m + 1, h => blt_of_lt q m (Nat.le_of_succ_le_succ h)

/-- **A vertex of small nonnegative displacement.** -/
theorem small_disp (dec : DecidableEq Cfg) (c m : Nat) (D : List Nat → Nat → Q) (L : Q)
    (neg : List Nat → Nat → Bool)
    (hT : ∀ v q, neg v q = true → ratPos.nn (ratR.neg (D v q)))
    (hF : ∀ v q, neg v q = false → ratPos.nn (D v q))
    (hbot : ∀ v q, atN v q = 0 → neg v q = false)
    (htop : ∀ v q, atN v q = c + 1 → ratPos.nn (ratR.neg (D v q)))
    (hlip : ∀ v w, v.length = m → w.length = m → (∀ q, q < m → atN v q ≤ atN w q + 1 ∧ atN w q ≤ atN v q + 1) →
      ∀ q, q < m → ratPos.nn (ratR.add (ratR.add L (D v q)) (ratR.neg (D w q)))) :
    ∃ w : List Nat, w.length = m ∧ (∀ q, q < m → atN w q ≤ c + 1) ∧ ∀ q, q < m →
      ratPos.nn (D w q) ∧ ratPos.nn (ratR.add L (ratR.neg (D w q))) := by
  obtain ⟨b, ps, i, hv, hA, w, hw, hwF⟩ := approx_simplex dec c m neg hbot
  have hbl : b.length = m := hv.1
  have hwl : w.length = m := (Kuhn16.vl_len_b ps b w hw).trans hbl
  refine ⟨w, hwl, ?_, ?_⟩
  · intro q hq
    have hc : cnt q ps ≤ 1 := by
      rw [hv.2.2.1 q, cnt_rngD_lt q m hq]
      exact Nat.le_refl 1
    have hb : Nat.blt q b.length = true := by
      rw [hbl]
      exact blt_of_lt q m hq
    have hbq : atN b q + 1 ≤ c + 1 := Kuhn17.ble_le (atN b q + 1) (c + 1) (hv.2.1 q)
    cases coord_two q ps b hc hb w hw with
    | inl e =>
      rw [e]
      exact Nat.le_trans (Nat.le_succ _) hbq
    | inr e =>
      rw [e]
      exact hbq
  intro q hq
  obtain ⟨v, hvm, hvq⟩ := hA q hq
  have hvl : v.length = m := (Kuhn16.vl_len_b ps b v hvm).trans hbl
  have hvneg : ratPos.nn (ratR.neg (D v q)) := by
    cases hvq with
    | inl h => exact hT v q h
    | inr h => exact htop v q h
  have hclose : ∀ r, r < m → atN v r ≤ atN w r + 1 ∧ atN w r ≤ atN v r + 1 := by
    intro r hr
    have hc : cnt r ps ≤ 1 := by
      rw [hv.2.2.1 r, cnt_rngD_lt r m hr]
      exact Nat.le_refl 1
    have hb : Nat.blt r b.length = true := by
      rw [hbl]
      exact blt_of_lt r m hr
    exact ⟨vert_close r ps b hc hb v w hvm hw, vert_close r ps b hc hb w v hw hvm⟩
  have hl := hlip v w hvl hwl hclose q hq
  refine ⟨hF w q (hwF q hq), ?_⟩
  have e : ratR.add L (ratR.neg (D w q))
      = ratR.add (ratR.add (ratR.add L (D v q)) (ratR.neg (D w q))) (ratR.neg (D v q)) := by lib_ring
  rw [e]
  exact ratPos.nn_add _ _ hl hvneg

end Kuhn27

#print axioms Kuhn27.blt_of_lt
#print axioms Kuhn27.small_disp
