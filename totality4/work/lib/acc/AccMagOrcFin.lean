/-
  lib/acc/AccMagOrcFin.lean — T46 shared library, P vs NP cell 5' (work/PNP_MAG.md, path 4: a hierarchy against
  oracle formulas). An oracle formula of oracle fan-in ≤ F only reads the oracle on lists of length ≤ F, so the
  quantifier "for every oracle" in LBloc ranges in effect over the finite tables on lengths ≤ F; this is what lets a
  diagonalization over (formula, oracle table) pairs be run by finite search.
    len_val          (valO O x l).length = lenOL l
    ev_agreeO        oracles that agree on lists of length ≤ F give the same value to every g with fiO g ≤ F
    truncO, trunc_eq the oracle cut off above length F (false there); it agrees with O up to F
    TruncAt          an oracle that is false above length F
    loc_of_trunc     a lower bound against all oracles that are false above length l is a localized lower bound
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMagDnf2

namespace LibAccMagOrcFin
open Found.Pnp815 LibAccMagLocal

theorem len_val (O : List Bool → Bool) (x : Nat → Bool) : ∀ l : OFL, (valO O x l).length = lenOL l
  | .nil => rfl
  | .cons _ l => congrArg (· + 1) (len_val O x l)

theorem le_max_l (a b : Nat) : a ≤ Nat.max a b := LibAccToLC.max_le_l a b
theorem le_max_r (a b : Nat) : b ≤ Nat.max a b := LibAccToLC.max_le_r a b

mutual
theorem ev_agreeO (O O' : List Bool → Bool) (x : Nat → Bool) (F : Nat) (hO : ∀ v : List Bool, v.length ≤ F → O v = O' v) : ∀ g : OF, fiO g ≤ F → evO O x g = evO O' x g
  | .var _, _ => rfl
  | .neg f, h => by show (!evO O x f) = !evO O' x f; rw [ev_agreeO O O' x F hO f h]
  | .andG l, h => (evL_agreeO O O' x F hO l h).1
  | .orG l, h => (evL_agreeO O O' x F hO l h).2.1
  | .modG m l, h => by
    show (match cntO O x m l with | 0 => false | _ + 1 => true) = (match cntO O' x m l with | 0 => false | _ + 1 => true)
    rw [(evL_agreeO O O' x F hO l h).2.2.1 m]
  | .orc l, h => by
    show O (valO O x l) = O' (valO O' x l)
    have hl : fiOL l ≤ F := Nat.le_trans (le_max_r _ _) h
    rw [(evL_agreeO O O' x F hO l hl).2.2.2]
    exact hO _ (by rw [len_val]; exact Nat.le_trans (le_max_l _ _) h)
theorem evL_agreeO (O O' : List Bool → Bool) (x : Nat → Bool) (F : Nat) (hO : ∀ v : List Bool, v.length ≤ F → O v = O' v) : ∀ l : OFL, fiOL l ≤ F →
    allO O x l = allO O' x l ∧ anyO O x l = anyO O' x l ∧ (∀ m, cntO O x m l = cntO O' x m l) ∧ valO O x l = valO O' x l
  | .nil, _ => ⟨rfl, rfl, fun _ => rfl, rfl⟩
  | .cons f l, h => by
    have hf : fiO f ≤ F := Nat.le_trans (le_max_l _ _) h
    have hl : fiOL l ≤ F := Nat.le_trans (le_max_r _ _) h
    have ef := ev_agreeO O O' x F hO f hf
    have el := evL_agreeO O O' x F hO l hl
    refine ⟨?_, ?_, fun m => ?_, ?_⟩
    · show (evO O x f && allO O x l) = (evO O' x f && allO O' x l); rw [ef, el.1]
    · show (evO O x f || anyO O x l) = (evO O' x f || anyO O' x l); rw [ef, el.2.1]
    · show (match evO O x f with | true => wrapM m (cntO O x m l + 1) | false => cntO O x m l) =
        (match evO O' x f with | true => wrapM m (cntO O' x m l + 1) | false => cntO O' x m l)
      rw [ef, el.2.2.1 m]
    · show evO O x f :: valO O x l = evO O' x f :: valO O' x l; rw [ef, el.2.2.2]
end

/-- the oracle cut off above length F. -/
def truncO (O : List Bool → Bool) (F : Nat) (v : List Bool) : Bool :=
  match Nat.ble v.length F with
  | true => O v
  | false => false

theorem trunc_eq (O : List Bool → Bool) (F : Nat) (v : List Bool) (h : v.length ≤ F) : O v = truncO O F v := by
  show O v = (match Nat.ble v.length F with | true => O v | false => false)
  rw [Nat.ble_eq_true_of_le h]

/-- an oracle that is false above length F. -/
def TruncAt (F : Nat) (O : List Bool → Bool) : Prop := ∀ v : List Bool, F < v.length → O v = false

theorem trunc_at (O : List Bool → Bool) (F : Nat) : TruncAt F (truncO O F) := fun v h => by
  show (match Nat.ble v.length F with | true => O v | false => false) = false
  have hb : Nat.ble v.length F = false := by
    cases e : Nat.ble v.length F with
    | false => rfl
    | true => exact absurd (Nat.le_of_ble_eq_true e) (Nat.not_le_of_gt h)
  rw [hb]

/-- **Only truncated oracles matter for a localized lower bound.** -/
theorem loc_of_trunc (L : (Nat → Bool) → Bool) (s l : Nat)
    (h : ∀ O, TruncAt l O → ∀ g : OF, szO g ≤ s → fiO g ≤ l → ∃ x, evO O x g ≠ L x) : LBloc L s l :=
  fun O g hs hl => match h (truncO O l) (trunc_at O l) g hs hl with
  | ⟨x, hx⟩ => ⟨x, fun e => hx ((ev_agreeO O (truncO O l) x l (trunc_eq O l) g hl).symm.trans e)⟩

end LibAccMagOrcFin

#print axioms LibAccMagOrcFin.len_val
#print axioms LibAccMagOrcFin.le_max_l
#print axioms LibAccMagOrcFin.le_max_r
#print axioms LibAccMagOrcFin.ev_agreeO
#print axioms LibAccMagOrcFin.evL_agreeO
#print axioms LibAccMagOrcFin.trunc_eq
#print axioms LibAccMagOrcFin.trunc_at
#print axioms LibAccMagOrcFin.loc_of_trunc
