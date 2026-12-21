/-
  lib/acc/AccEwHit.lean — T46 shared library, P vs NP cell 4 (A3-EW), attack A4 on the NP block: the gap form
  (Murray–Williams Thm 1.4 needs only Gap-UNSAT: tell unsatisfiable circuits from those accepting at least a quarter
  of the inputs) from a hitting set. The polynomial routes (size, degree) reach the truth-table size in the linear
  regime (AccEwBlow.bt_blowup); a hitting set avoids building any table.
    cntT C ws           number of words of ws accepted by C
    Dense C ell         2^ell ≤ 4·cntT C (cube ell) (accepts at least a quarter)
    Hits H Cs ell       every dense C in the family Cs is accepted somewhere on H
    gap_unsat           C unsatisfiable on ell-bit words ⇒ anyB C H = false (H of ell-bit words)
    gap_dense           Hits H Cs ell, C in Cs dense ⇒ anyB C H = true
    gap_count           the decision anyB C H reads |H| words
    HitTarget, hit_gap  hitting sets of size 2^(r ell) at every length give the gap decision with 2^(r ell) reads
  So LinSat in gap form reduces to HitTarget for ACC0 circuits of size 2^(εℓ) with r ℓ = (1−ε)ℓ, H built within
  that time.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSatTotal

namespace LibAccEwHit
open LibAccEwSplit

/-- accepted words. -/
def cntT (C : List Bool → Bool) : List (List Bool) → Nat
  | [] => 0
  | w :: ws => cntT C ws + (match C w with | true => 1 | false => 0)

def Dense (C : List Bool → Bool) (ell : Nat) : Prop := 2 ^ ell ≤ 4 * cntT C (cube ell)

/-- membership in a list of tests, by own recursion. -/
def MemL (C : List Bool → Bool) : List (List Bool → Bool) → Prop
  | [] => False
  | D :: Ds => C = D ∨ MemL C Ds

def Hits (H : List (List Bool)) (Cs : List (List Bool → Bool)) (ell : Nat) : Prop :=
  ∀ C, MemL C Cs → Dense C ell → anyB C H = true

/-- all words of H have ell bits. -/
def AllLen (ell : Nat) : List (List Bool) → Prop
  | [] => True
  | w :: ws => w.length = ell ∧ AllLen ell ws

/-- **Unsatisfiable: the search on H says false.** -/
theorem gap_unsat (C : List Bool → Bool) (ell : Nat) (hC : ∀ w : List Bool, w.length = ell → C w = false) :
    ∀ H : List (List Bool), AllLen ell H → anyB C H = false
  | [], _ => rfl
  | w :: H, ⟨hw, hH⟩ => by
    show (C w || anyB C H) = false
    rw [hC w hw, gap_unsat C ell hC H hH]
    rfl

/-- **Dense: the search on a hitting set says true.** -/
theorem gap_dense (H : List (List Bool)) (Cs : List (List Bool → Bool)) (ell : Nat) (hH : Hits H Cs ell)
    (C : List Bool → Bool) (hm : MemL C Cs) (hd : Dense C ell) : anyB C H = true := hH C hm hd

/-- the search with its reads. -/
def anyCnt (C : List Bool → Bool) : List (List Bool) → Bool × Nat
  | [] => (false, 0)
  | w :: ws => (C w || (anyCnt C ws).1, (anyCnt C ws).2 + 1)

theorem gap_count (C : List Bool → Bool) : ∀ H : List (List Bool), anyCnt C H = (anyB C H, H.length)
  | [] => rfl
  | w :: H => by
    show (C w || (anyCnt C H).1, (anyCnt C H).2 + 1) = (C w || anyB C H, H.length + 1)
    rw [gap_count C H]

/-- the target of attack A4: hitting sets of size 2^(r ell) for a circuit family at every length. -/
def HitTarget (fam : Nat → List (List Bool → Bool)) (r : Nat → Nat) : Prop :=
  ∀ ell, ∃ H : List (List Bool), AllLen ell H ∧ H.length ≤ 2 ^ r ell ∧ Hits H (fam ell) ell

/-- **The target gives the gap decision with at most 2^(r ell) reads at every length.** -/
theorem hit_gap (fam : Nat → List (List Bool → Bool)) (r : Nat → Nat) (hT : HitTarget fam r) (ell : Nat) :
    ∃ H : List (List Bool),
      (∀ C, MemL C (fam ell) → Dense C ell → (anyCnt C H).1 = true) ∧
      (∀ C : List Bool → Bool, (∀ w : List Bool, w.length = ell → C w = false) → (anyCnt C H).1 = false) ∧
      (∀ C, (anyCnt C H).2 ≤ 2 ^ r ell) := by
  have ⟨H, hl, hn, hh⟩ := hT ell
  refine ⟨H, fun C hm hd => ?_, fun C hC => ?_, fun C => ?_⟩
  · rw [gap_count]; exact hh C hm hd
  · rw [gap_count]; exact gap_unsat C ell hC H hl
  · rw [gap_count]; exact hn

end LibAccEwHit

#print axioms LibAccEwHit.gap_unsat
#print axioms LibAccEwHit.gap_dense
#print axioms LibAccEwHit.gap_count
#print axioms LibAccEwHit.hit_gap
