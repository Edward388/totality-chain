/-
  T330 piece 1469. found/Pnp1469 -- two read-back facts for the cover meaning (route (a)-2, PNP_MAP
  note 91 progress 104, (v)(vi)): jAny of Pnp1466 is true only for the value of some entry, so a block
  number unequal to every J entry is off the J test; and the fixed-width bits bitsW of Pnp1385 read
  back a list of that width from its value, so a block number field of width W is bitsW W of its value.

  jany_ex, jany_false, hlf_even, hlf_odd, bitsW_binV.
    * jany_ex, jany_false, hlf_even, hlf_odd, bitsW_binV.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1468
import found.Pnp1385

namespace Found.Pnp1469

open Found.Pnp774 (binV)
open Found.Pnp1279 (eq_of_beq)
open Found.Pnp1385 (hlf bitsW)
open Found.Pnp1446 (jE)
open Found.Pnp1466 (jAny)

theorem jany_ex (xs : List (List Bool)) (k P W u : Nat) :
    forall n, jAny xs k P W n u = true -> Exists fun e => e < n /\ binV (jE xs k P W e) = u
  | 0, h => nomatch h
  | n + 1, h => by
    cases ha : jAny xs k P W n u with
    | true =>
      obtain ⟨e, he, ee⟩ := jany_ex xs k P W u n ha
      exact ⟨e, Nat.lt_succ_of_lt he, ee⟩
    | false =>
      have hb : Nat.beq (binV (jE xs k P W n)) u = true := by
        have t : (jAny xs k P W n u || Nat.beq (binV (jE xs k P W n)) u) = true := h
        rw [ha] at t; exact t
      exact ⟨n, Nat.lt_succ_self n, eq_of_beq _ _ hb⟩

theorem jany_false (xs : List (List Bool)) (k P W n u : Nat)
    (h : forall e, e < n -> binV (jE xs k P W e) ≠ u) : jAny xs k P W n u = false := by
  cases ha : jAny xs k P W n u with
  | false => rfl
  | true =>
    obtain ⟨e, he, ee⟩ := jany_ex xs k P W u n ha
    exact absurd ee (h e he)

theorem hlf_even : forall v, hlf (2 * v) = (v, false)
  | 0 => rfl
  | v + 1 => by
    have e : 2 * (v + 1) = 2 * v + 1 + 1 := rfl
    rw [e]
    show (match hlf (2 * v + 1) with | (q, false) => (q, true) | (q, true) => (q + 1, false)) = (v + 1, false)
    have h1 : hlf (2 * v + 1) = (v, true) := by
      show (match hlf (2 * v) with | (q, false) => (q, true) | (q, true) => (q + 1, false)) = (v, true)
      rw [hlf_even v]
    rw [h1]

theorem hlf_odd (v : Nat) : hlf (2 * v + 1) = (v, true) := by
  show (match hlf (2 * v) with | (q, false) => (q, true) | (q, true) => (q + 1, false)) = (v, true)
  rw [hlf_even v]

theorem bitsW_binV : forall (l : List Bool), bitsW l.length (binV l) = l
  | [] => rfl
  | false :: t => by
    show (hlf (2 * binV t)).2 :: bitsW t.length (hlf (2 * binV t)).1 = false :: t
    rw [hlf_even, bitsW_binV t]
  | true :: t => by
    show (hlf (2 * binV t + 1)).2 :: bitsW t.length (hlf (2 * binV t + 1)).1 = true :: t
    rw [hlf_odd, bitsW_binV t]

end Found.Pnp1469

#print axioms Found.Pnp1469.jany_ex
#print axioms Found.Pnp1469.jany_false
#print axioms Found.Pnp1469.hlf_even
#print axioms Found.Pnp1469.hlf_odd
#print axioms Found.Pnp1469.bitsW_binV
