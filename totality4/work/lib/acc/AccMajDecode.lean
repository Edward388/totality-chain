/-
  lib/acc/AccMajDecode.lean — T46 shared library, P vs NP cell 4 (A3-EW), PCP soundness algebra (P3c, first
  step): the majority decoding as a function. decM els z ws returns the first element of els that has a strict
  majority among the votes ws, and z when there is none. If some value v has a strict majority, decM returns v
  (decM_maj, by maj_unique), provided v is listed in els. So on every point where the table value has a strict
  majority of its line votes, the decoded function equals the table (decode_eq_table); with line_test_count the
  decoded function differs from the table on at most 2 (failures) / V points.
    firstMaj, firstMaj_sound, firstMaj_some, decM, decM_maj, decode_eq_table
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSZMulti

namespace LibAccMajDecode
open DetChain LibRing LibPoly LibAccMultiLine LibAccMajVote LibAccLineTest

variable {R : Type} [DecidableEq R]

/-- The first element of els with a strict majority among ws. -/
def firstMaj (ws : List R) : List R → Option R
  | [] => none
  | v :: els => match Nat.blt ws.length (2 * cntV v ws) with
    | true => some v
    | false => firstMaj ws els

theorem firstMaj_sound (ws : List R) : ∀ (els : List R) (u : R), firstMaj ws els = some u →
    ws.length < 2 * cntV u ws
  | [], _, h => nomatch h
  | v :: els, u, h => by
    revert h
    show (match Nat.blt ws.length (2 * cntV v ws) with | true => some v | false => firstMaj ws els) = some u → _
    cases hb : Nat.blt ws.length (2 * cntV v ws) with
    | true =>
      intro h
      have e : v = u := Option.some.inj h
      subst e
      exact Nat.le_of_ble_eq_true hb
    | false => exact firstMaj_sound ws els u

theorem firstMaj_some (ws : List R) (v : R) (hv : ws.length < 2 * cntV v ws) :
    ∀ els : List R, v ∈ els → ∃ u, firstMaj ws els = some u
  | [], h => nomatch h
  | w :: els, h => by
    show ∃ u, (match Nat.blt ws.length (2 * cntV w ws) with | true => some w | false => firstMaj ws els) = some u
    cases hb : Nat.blt ws.length (2 * cntV w ws) with
    | true => exact ⟨w, rfl⟩
    | false =>
      cases h with
      | head =>
        have h1 : Nat.ble (ws.length + 1) (2 * cntV v ws) = true := Nat.ble_eq_true_of_le hv
        have h2 : Nat.ble (ws.length + 1) (2 * cntV v ws) = false := hb
        rw [h1] at h2; exact nomatch h2
      | tail _ h2 => exact firstMaj_some ws v hv els h2

/-- The majority decoding with default z. -/
def decM (els : List R) (z : R) (ws : List R) : R :=
  match firstMaj ws els with
  | some u => u
  | none => z

/-- **A strict majority value is decoded.** -/
theorem decM_maj (els : List R) (z : R) (ws : List R) (v : R) (hv : ws.length < 2 * cntV v ws) (hm : v ∈ els) :
    decM els z ws = v := by
  unfold decM
  cases h : firstMaj ws els with
  | none => match firstMaj_some ws v hv els hm with
    | ⟨u, hu⟩ => rw [h] at hu; exact nomatch hu
  | some u => exact maj_unique u v ws (firstMaj_sound ws els u h) hv

/-- **On points where the table value has a strict majority of its line votes, decoding returns the table.** -/
theorem decode_eq_table (K : CRing R) (k : Nat) (f : List R → R) (Lt : List R → List R → List R)
    (ps : List (List R × R)) (els : List R) (hc : ∀ a, a ∈ els) (z : R) (y : List R)
    (hy : Nat.blt ps.length (2 * cntV (f y) (votesAt K k Lt y ps)) = true) :
    decM els z (votesAt K k Lt y ps) = f y :=
  decM_maj els z _ (f y) (by rw [len_votesAt]; exact Nat.le_of_ble_eq_true hy) (hc (f y))

end LibAccMajDecode

#print axioms LibAccMajDecode.firstMaj_sound
#print axioms LibAccMajDecode.firstMaj_some
#print axioms LibAccMajDecode.decM_maj
#print axioms LibAccMajDecode.decode_eq_table
