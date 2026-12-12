/-
  ns/Kuhn9.lean — T37 goal NS-CN1c-2 (validity): the facet-neighbour map nb of ns/Kuhn3 keeps valid
  configurations: the base b has n entries, all < M, the direction list ps is a permutation of 0, …, n − 1 (same
  count of every k as Kuhn8.rngD n), and i ≤ n. So nb is an involution of the finite set of valid configurations.
    bk, cnt_cons, cnt_snoc, cnt_swap, cnt_last_init     counts are kept by rotation and swaps
    len_inc, len_dec, at_inc_ne, at_dec_le, blt_mono      the base stays in the cube
    lt_of_cnt, head_in                                    a direction is a coordinate (Kuhn3.HeadIn)
    Valid, nb_valid
  Lean 4 core plus ns/Kuhn5, ns/Kuhn8. Proofs by hand.
-/
import ns.Kuhn5
import ns.Kuhn8

namespace Kuhn9
open Kuhn3 Kuhn4 Kuhn5 Kuhn8

/-- 1 if x = k, else 0. -/
def bk (x k : Nat) : Nat :=
  match Nat.beq x k with
  | true => 1
  | false => 0

theorem cnt_cons (k x : Nat) (l : List Nat) : cnt k (x :: l) = cnt k l + bk x k := by
  cases h : Nat.beq x k with
  | true =>
    rw [cnt_cons_t k x l h]
    unfold bk
    rw [h]
  | false =>
    rw [cnt_cons_f k x l h]
    unfold bk
    rw [h]
    rfl

theorem cnt_snoc (k p : Nat) : ∀ r : List Nat, cnt k (r ++ [p]) = cnt k (p :: r)
  | [] => rfl
  | x :: r => by
    show cnt k (x :: (r ++ [p])) = cnt k (p :: x :: r)
    rw [cnt_cons, cnt_snoc k p r, cnt_cons, cnt_cons, cnt_cons, Nat.add_right_comm]

theorem cnt_swap (k : Nat) : ∀ (l : List Nat) (j : Nat), cnt k (swapAt l j) = cnt k l
  | [], _ => rfl
  | [_], _ => rfl
  | x :: y :: r, 0 => by
    show cnt k (y :: x :: r) = cnt k (x :: y :: r)
    rw [cnt_cons, cnt_cons, cnt_cons, cnt_cons, Nat.add_right_comm]
  | x :: y :: r, j + 1 => by
    show cnt k (x :: swapAt (y :: r) j) = cnt k (x :: y :: r)
    rw [cnt_cons, cnt_cons k x (y :: r), cnt_swap k (y :: r) j]

theorem cnt_last_init (k : Nat) (l : List Nat) (h : 0 < l.length) : cnt k (lastL l :: initL l) = cnt k l := by
  rw [← cnt_snoc k (lastL l) (initL l), snoc_init l h]

theorem len_inc : ∀ (b : List Nat) (p : Nat), (incAt b p).length = b.length
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, k + 1 => by
    show (incAt xs k).length + 1 = xs.length + 1
    rw [len_inc xs k]

theorem len_dec : ∀ (b : List Nat) (p : Nat), (decAt b p).length = b.length
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, k + 1 => by
    show (decAt xs k).length + 1 = xs.length + 1
    rw [len_dec xs k]

theorem at_inc_ne : ∀ (b : List Nat) (p q : Nat), Nat.beq q p = false → atN (incAt b p) q = atN b q
  | [], _, _, _ => rfl
  | _ :: _, 0, 0, h => Bool.noConfusion h
  | _ :: _, 0, _ + 1, _ => rfl
  | _ :: _, _ + 1, 0, _ => rfl
  | _ :: xs, p + 1, q + 1, h => at_inc_ne xs p q h

theorem pred_le : ∀ x : Nat, x - 1 ≤ x
  | 0 => Nat.le_refl 0
  | y + 1 => Nat.le_succ y

theorem at_dec_le : ∀ (b : List Nat) (p q : Nat), atN (decAt b p) q ≤ atN b q
  | [], _, _ => Nat.le_refl 0
  | x :: _, 0, 0 => pred_le x
  | _ :: _, 0, _ + 1 => Nat.le_refl _
  | _ :: _, _ + 1, 0 => Nat.le_refl _
  | _ :: xs, p + 1, q + 1 => at_dec_le xs p q

theorem blt_mono {c a M : Nat} (h : c ≤ a) (ha : Nat.blt a M = true) : Nat.blt c M = true :=
  Nat.ble_eq_true_of_le (Nat.le_trans (Nat.succ_le_succ h) (Nat.le_of_ble_eq_true ha))

theorem lt_of_cnt (k : Nat) : ∀ n : Nat, 0 < cnt k (rngD n) → k < n
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | n + 1, h => by
    cases hb : Nat.beq n k with
    | true =>
      have e : n = k := eq_of_beq n k hb
      rw [← e]
      exact Nat.lt_succ_self n
    | false =>
      have h' : 0 < cnt k (rngD n) := by
        have e : cnt k (n :: rngD n) = cnt k (rngD n) := cnt_cons_f k n (rngD n) hb
        rw [← e]
        exact h
      exact Nat.lt_trans (lt_of_cnt k n h') (Nat.lt_succ_self n)

/-- A valid configuration of the Kuhn triangulation of the grid box {0, …, M}ⁿ. -/
def Valid (M n : Nat) (x : List Nat × List Nat × Nat) : Prop :=
  x.1.length = n ∧ (∀ q, Nat.blt (atN x.1 q) M = true) ∧ (∀ k, cnt k x.2.1 = cnt k (rngD n)) ∧
    x.2.1.length = n ∧ x.2.2 ≤ n

theorem head_in (n p : Nat) (b r : List Nat) (hb : b.length = n) (hc : ∀ k, cnt k (p :: r) = cnt k (rngD n)) :
    Nat.blt p b.length = true := by
  have h1 : cnt p (p :: r) = cnt p r + 1 := cnt_cons_t p p r (beq_self p)
  have h2 : 0 < cnt p (rngD n) := by
    rw [← hc p, h1]
    exact Nat.succ_pos _
  rw [hb]
  exact Nat.ble_eq_true_of_le (lt_of_cnt p n h2)

/-- **The neighbour map keeps valid configurations.** -/
theorem nb_valid (M n : Nat) (b ps : List Nat) (i : Nat) (h : Valid M n (b, ps, i)) : Valid M n (nb M (b, ps, i)) := by
  obtain ⟨hb, hM, hc, hl, hi⟩ := h
  match ps, i, hc, hl, hi with
  | [], 0, hc, hl, hi => exact ⟨hb, hM, hc, hl, hi⟩
  | p :: r, 0, hc, hl, hi =>
    have hp : Nat.blt p b.length = true := head_in n p b r hb hc
    cases hk : Nat.blt (atN b p + 1) M with
    | false =>
      have e : nb M (b, p :: r, 0) = (b, p :: r, 0) := by
        show (match Nat.blt (atN b p + 1) M with
          | true => (incAt b p, r ++ [p], r.length + 1)
          | false => (b, p :: r, 0)) = (b, p :: r, 0)
        rw [hk]
      rw [e]
      exact ⟨hb, hM, hc, hl, hi⟩
    | true =>
      have e : nb M (b, p :: r, 0) = (incAt b p, r ++ [p], r.length + 1) := by
        show (match Nat.blt (atN b p + 1) M with
          | true => (incAt b p, r ++ [p], r.length + 1)
          | false => (b, p :: r, 0)) = (incAt b p, r ++ [p], r.length + 1)
        rw [hk]
      rw [e]
      refine ⟨(len_inc b p).trans hb, fun q => ?_, fun k => (cnt_snoc k p r).trans (hc k), ?_, Nat.le_of_eq hl⟩
      · cases hq : Nat.beq q p with
        | true =>
          rw [eq_of_beq q p hq, at_inc b p hp]
          exact hk
        | false =>
          rw [at_inc_ne b p q hq]
          exact hM q
      · show (r ++ [p]).length = n
        rw [len_snoc p r]
        exact hl
  | ps, j + 1, hc, hl, hi =>
    cases hc' : Nat.beq (j + 1) ps.length with
    | false =>
      have e : nb M (b, ps, j + 1) = (b, swapAt ps j, j + 1) := by
        show (match Nat.beq (j + 1) ps.length with
          | true =>
            match atN b (lastL ps) with
            | 0 => (b, ps, j + 1)
            | _ + 1 => (decAt b (lastL ps), lastL ps :: initL ps, 0)
          | false => (b, swapAt ps j, j + 1)) = (b, swapAt ps j, j + 1)
        rw [hc']
      rw [e]
      exact ⟨hb, hM, fun k => (cnt_swap k ps j).trans (hc k), (len_swap ps j).trans hl, hi⟩
    | true =>
      have hlen : j + 1 = ps.length := eq_of_beq _ _ hc'
      have hpos : 0 < ps.length := hlen ▸ Nat.succ_pos j
      cases ha : atN b (lastL ps) with
      | zero =>
        have e : nb M (b, ps, j + 1) = (b, ps, j + 1) := by
          show (match Nat.beq (j + 1) ps.length with
            | true =>
              match atN b (lastL ps) with
              | 0 => (b, ps, j + 1)
              | _ + 1 => (decAt b (lastL ps), lastL ps :: initL ps, 0)
            | false => (b, swapAt ps j, j + 1)) = (b, ps, j + 1)
          rw [hc', ha]
        rw [e]
        exact ⟨hb, hM, hc, hl, hi⟩
      | succ x =>
        have e : nb M (b, ps, j + 1) = (decAt b (lastL ps), lastL ps :: initL ps, 0) := by
          show (match Nat.beq (j + 1) ps.length with
            | true =>
              match atN b (lastL ps) with
              | 0 => (b, ps, j + 1)
              | _ + 1 => (decAt b (lastL ps), lastL ps :: initL ps, 0)
            | false => (b, swapAt ps j, j + 1)) = (decAt b (lastL ps), lastL ps :: initL ps, 0)
          rw [hc', ha]
        rw [e]
        exact ⟨(len_dec b _).trans hb, fun q => blt_mono (at_dec_le b (lastL ps) q) (hM q),
          fun k => (cnt_last_init k ps hpos).trans (hc k), (len_init ps hpos).trans hl, Nat.zero_le n⟩

end Kuhn9

#print axioms Kuhn9.bk
#print axioms Kuhn9.cnt_cons
#print axioms Kuhn9.cnt_snoc
#print axioms Kuhn9.cnt_swap
#print axioms Kuhn9.cnt_last_init
#print axioms Kuhn9.len_inc
#print axioms Kuhn9.len_dec
#print axioms Kuhn9.at_inc_ne
#print axioms Kuhn9.pred_le
#print axioms Kuhn9.at_dec_le
#print axioms Kuhn9.blt_mono
#print axioms Kuhn9.lt_of_cnt
#print axioms Kuhn9.Valid
#print axioms Kuhn9.head_in
#print axioms Kuhn9.nb_valid
