/-
  lib/acc/AccFieldCost14.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), M4 count F14: the seed lists of
  the gate list glOf actually used by LD/FD. Its prime indices are kd and the entries nthD ps i (i < R), so if these
  are at most Q then AllK Q holds (allK_glOf), glOf has L entries (len_glOf), and the seed lists cost at most
  L·SD e B t Q K (seeds_glOf).
    kAt_le, allK_glOf, len_glOf, seeds_glOf
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFieldCost13

namespace LibAccFieldCost14
open LibAccToLCGL LibAccFieldCost13 LibAccFieldCost12 LibMod

theorem kAt_le (R : Nat) (ps : List Nat) (kd Q : Nat) (hkd : kd ≤ Q)
    (hps : ∀ i, i < R → LibAccPrimeList.nthD ps i ≤ Q) : ∀ l, kAt R ps kd l ≤ Q
  | 0 => hkd
  | l + 1 => by
    show (match Nat.blt (md (R + 1) l) R with
      | true => LibAccPrimeList.nthD ps (md (R + 1) l)
      | false => kd) ≤ Q
    cases h : Nat.blt (md (R + 1) l) R with
    | true => exact hps _ (Nat.le_of_ble_eq_true h)
    | false => exact hkd

theorem allK_glOf (S : List LibAccTimedSlots.Slot) (R : Nat) (ps : List Nat) (kd n t Q : Nat) (hkd : kd ≤ Q)
    (hps : ∀ i, i < R → LibAccPrimeList.nthD ps i ≤ Q) : ∀ L, AllK Q (glOf S R ps kd n t L)
  | 0 => trivial
  | L + 1 => ⟨kAt_le R ps kd Q hkd hps (L + 1), allK_glOf S R ps kd n t Q hkd hps L⟩

theorem len_glOf (S : List LibAccTimedSlots.Slot) (R : Nat) (ps : List Nat) (kd n t : Nat) : ∀ L, (glOf S R ps kd n t L).length = L
  | 0 => rfl
  | L + 1 => congrArg (· + 1) (len_glOf S R ps kd n t L)

/-- **The seed lists of glOf.** -/
theorem seeds_glOf (e B t' : Nat) (S : List LibAccTimedSlots.Slot) (R : Nat) (ps : List Nat) (kd n t Q K L : Nat) (hK : e + 1 ≤ 2 ^ K)
    (hkd : kd ≤ Q) (hps : ∀ i, i < R → LibAccPrimeList.nthD ps i ≤ Q) :
    (vecsC e B t' (glOf S R ps kd n t L)).2 ≤ L * SD e B t' Q K := by
  have h := vecsC_le e B t' Q K hK (glOf S R ps kd n t L) (allK_glOf S R ps kd n t Q hkd hps L)
  rw [len_glOf] at h
  exact h

end LibAccFieldCost14

#print axioms LibAccFieldCost14.kAt_le
#print axioms LibAccFieldCost14.allK_glOf
#print axioms LibAccFieldCost14.len_glOf
#print axioms LibAccFieldCost14.seeds_glOf
