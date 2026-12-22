/-
  T330 piece 2594. found/Pnp2594 -- H67 path (i), piece K2c: majority vote of a good word computes f.
  With wr g y = (g y xor f y) and k + 1 = 2h, a word of k voters with fewer than h wrong voters at every point has
  threshold vote [at least h voters say 1] equal to f at every point (vote_ok). Combined with Pnp2592.good_word this
  is the majority step of OPS 2018 Lemma 23 (hm.pdf, original checked): if at every point D * (wrong voters) <= r
  and |pts| 2^k < D^h, then k voters from R vote f correctly on all points (maj_exists).
    * wcnt_congr, wcnt_split, vote_ok, maj_exists.
  CIC dependence: none.
-/
import found.Pnp2592
namespace Found.Pnp2594
set_option autoImplicit false
open Found.Pnp2591 (wcnt ucnt wu)

section
variable {A : Type}

theorem wcnt_congr (m q : A -> Bool) (h : forall g, m g = q g) : forall T : List A, wcnt m T = wcnt q T
  | [] => rfl
  | g :: T => by show cond (m g) 1 0 + wcnt m T = cond (q g) 1 0 + wcnt q T; rw [h g, wcnt_congr m q h T]

theorem ucnt_not (m : A -> Bool) : forall T : List A, ucnt m T = wcnt (fun g => !(m g)) T
  | [] => rfl
  | g :: T => by
    show cond (m g) 0 1 + ucnt m T = cond (!(m g)) 1 0 + wcnt _ T
    rw [ucnt_not m T]; cases m g <;> rfl

theorem wcnt_split (m : A -> Bool) (T : List A) : wcnt m T + wcnt (fun g => !(m g)) T = T.length := by
  rw [<- ucnt_not]; exact wu m T

/-- **Threshold vote of a word with few wrong voters is correct.** -/
theorem vote_ok (v : A -> Bool) (b : Bool) (T : List A) (k h : Nat) (hk : T.length = k) (hkh : k + 1 = h + h)
    (hw : wcnt (fun g => xor (v g) b) T < h) : Nat.ble h (wcnt v T) = b := by
  have sp := wcnt_split v T
  cases b with
  | false =>
    rw [wcnt_congr (fun g => xor (v g) false) v (fun g => by cases v g <;> rfl) T] at hw
    cases hb : Nat.ble h (wcnt v T) with
    | false => rfl
    | true => exact absurd (Nat.le_of_ble_eq_true hb) (Nat.not_le_of_lt hw)
  | true =>
    rw [wcnt_congr (fun g => xor (v g) true) (fun g => !(v g)) (fun g => by cases v g <;> rfl) T] at hw
    apply Nat.ble_eq_true_of_le
    cases Found.Pnp2581.lt_or_ge' (wcnt v T) h with
    | inr g => exact g
    | inl l =>
      apply False.elim
      have s2 : wcnt v T + wcnt (fun g => !(v g)) T + 1 = h + h := by rw [sp, hk, hkh]
      have e1 := Nat.add_le_add (Nat.succ_le_of_lt l) (Nat.succ_le_of_lt hw)
      have e2 : wcnt v T + 1 + (wcnt (fun g => !(v g)) T + 1) = wcnt v T + wcnt (fun g => !(v g)) T + 1 + 1 := by lib_nat
      rw [e2, <- s2] at e1
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) e1)
end

/-- **OPS Lemma 23, majority step: k voters from R vote f correctly on every point.** -/
theorem maj_exists {A P : Type} (ev : A -> P -> Bool) (f : P -> Bool) (R : List A) (pts : List P) (k h D : Nat)
    (hr : 1 ≤ R.length) (hkh : k + 1 = h + h)
    (hD : forall y, D * wcnt (fun g => xor (ev g y) (f y)) R ≤ R.length) (hN : pts.length * 2 ^ k < D ^ h) :
    exists T : List A, T.length = k /\ (forall g, List.Mem g T -> List.Mem g R) /\
      forall y, List.Mem y pts -> Nat.ble h (wcnt (fun g => ev g y) T) = f y := by
  obtain ⟨T, hl, hR, hw⟩ := Found.Pnp2592.good_word (fun g y => xor (ev g y) (f y)) R pts k h D hr hD hN
  exact ⟨T, hl, hR, fun y hy => vote_ok (fun g => ev g y) (f y) T k h hl hkh (hw y hy)⟩

end Found.Pnp2594

#print axioms Found.Pnp2594.wcnt_congr
#print axioms Found.Pnp2594.ucnt_not
#print axioms Found.Pnp2594.wcnt_split
#print axioms Found.Pnp2594.vote_ok
#print axioms Found.Pnp2594.maj_exists
