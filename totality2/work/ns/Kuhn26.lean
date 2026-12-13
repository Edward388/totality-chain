/-
  ns/Kuhn26.lean — T37 goal NS-CN1c-5 (the vertices of a Kuhn simplex are close): if the direction q occurs at most
  once among the directions ps, every vertex v of the simplex (b, ps) has v_q = b_q or v_q = b_q + 1; so any two
  vertices v, w satisfy v_q ≤ w_q + 1. (For a valid configuration ps is a permutation of 0, …, n − 1.)
    beq_flip     Nat.beq p q = false ⇒ Nat.beq q p = false
    zero_of_le   c + 1 ≤ 1 ⇒ c = 0
    coord_two    v_q ∈ {b_q, b_q + 1}
    vert_close   v_q ≤ w_q + 1
  Lean 4 core plus ns/Kuhn16. Proofs by hand.
-/
import ns.Kuhn16

namespace Kuhn26
open Kuhn3 Kuhn5 Kuhn6 Kuhn7 Kuhn9 Kuhn16

theorem beq_flip (p q : Nat) (h : Nat.beq p q = false) : Nat.beq q p = false := by
  cases h2 : Nat.beq q p with
  | false => rfl
  | true =>
    have e := eq_of_beq q p h2
    rw [e, beq_self] at h
    exact Bool.noConfusion h

theorem zero_of_le (c : Nat) (h : c + 1 ≤ 1) : c = 0 := by
  cases c with
  | zero => rfl
  | succ k => exact absurd (Nat.le_of_succ_le_succ h) (Nat.not_succ_le_zero k)

/-- **Each coordinate of a vertex is b_q or b_q + 1.** -/
theorem coord_two (q : Nat) : ∀ (ps b : List Nat), cnt q ps ≤ 1 → Nat.blt q b.length = true →
    ∀ v, v ∈ vl b ps → atN v q = atN b q ∨ atN v q = atN b q + 1
  | [], _, _, _, v, hv => by
    cases hv with
    | head => exact Or.inl rfl
    | tail _ h => exact nomatch h
  | p :: r, b, hc, hb, v, hv => by
    cases hv with
    | head => exact Or.inl rfl
    | tail _ h =>
      cases hpq : Nat.beq p q with
      | true =>
        have e : p = q := eq_of_beq p q hpq
        have hc' : cnt q (p :: r) = cnt q r + 1 := cnt_cons_t q p r hpq
        rw [hc'] at hc
        have h0 : cnt q r = 0 := zero_of_le _ hc
        have hq : ¬ q ∈ r := fun m => by
          have t := cnt_pos_mem q r m
          rw [h0] at t
          exact Nat.lt_irrefl 0 t
        have k := coord_keep q r (incAt b p) hq v h
        rw [k, e]
        exact Or.inr (at_inc b q hb)
      | false =>
        have hqp : Nat.beq q p = false := beq_flip p q hpq
        have hc' : cnt q (p :: r) = cnt q r := cnt_cons_f q p r hpq
        rw [hc'] at hc
        have hb' : Nat.blt q (incAt b p).length = true := by
          rw [len_inc b p]
          exact hb
        have ih := coord_two q r (incAt b p) hc hb' v h
        rw [at_inc_ne b p q hqp] at ih
        exact ih

/-- **Two vertices differ by at most one in each coordinate.** -/
theorem vert_close (q : Nat) (ps b : List Nat) (hc : cnt q ps ≤ 1) (hb : Nat.blt q b.length = true)
    (v w : List Nat) (hv : v ∈ vl b ps) (hw : w ∈ vl b ps) : atN v q ≤ atN w q + 1 := by
  have hv2 := coord_two q ps b hc hb v hv
  have hw2 := coord_two q ps b hc hb w hw
  have hvb : atN v q ≤ atN b q + 1 := by
    cases hv2 with
    | inl e => rw [e]; exact Nat.le_succ _
    | inr e => rw [e]; exact Nat.le_refl _
  have hbw : atN b q ≤ atN w q := by
    cases hw2 with
    | inl e => rw [e]; exact Nat.le_refl _
    | inr e => rw [e]; exact Nat.le_succ _
  exact Nat.le_trans hvb (Nat.succ_le_succ hbw)

end Kuhn26

#print axioms Kuhn26.beq_flip
#print axioms Kuhn26.zero_of_le
#print axioms Kuhn26.coord_two
#print axioms Kuhn26.vert_close
