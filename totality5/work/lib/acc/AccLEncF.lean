/-
  lib/acc/AccLEncF.lean — T46 shared library, P vs NP cell 4 (A3-EW), amplification: the field tables satisfy the
  hypotheses of len_preI. Every member of rowFrom g s N has a property every g i has (mem_rowFrom); a table
  tabL g N with entries ≤ N has N rows of length N with entries ≤ N (len_tabL, tab_ok); so the L′ prefix built from
  the addition and multiplication tables of F, with A of length ≤ |F| and entries ≤ |F|, has length at most the
  bound of len_preI with N = |F| (len_preF).
    mem_rowFrom, len_tabL, tab_ok, len_preF
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccLEnc

namespace LibAccLEncF
open LibAccFieldTable LibKumTower LibAccLEnc

theorem mem_rowFrom {α : Type} (P : α → Prop) (g : Nat → α) (hP : ∀ i, P (g i)) :
    ∀ (N s : Nat) (r : α), r ∈ rowFrom g s N → P r
  | 0, _, _, h => nomatch h
  | N + 1, s, r, h => by
    cases h with
    | head => exact hP s
    | tail _ h' => exact mem_rowFrom P g hP N (s + 1) r h'

theorem len_tabL (g : Nat → Nat → Nat) (N : Nat) : (tabL g N).length = N := len_rowFrom _ 0 N

theorem tab_ok (g : Nat → Nat → Nat) (N : Nat) (hg : ∀ i j, g i j ≤ N) :
    ∀ r, r ∈ tabL g N → r.length ≤ N ∧ ∀ a, a ∈ r → a ≤ N := by
  intro r hr
  unfold tabL at hr
  exact mem_rowFrom (fun r : List Nat => r.length ≤ N ∧ ∀ a, a ∈ r → a ≤ N) (fun i => rowFrom (g i) 0 N)
    (fun i => ⟨Nat.le_of_eq (len_rowFrom (g i) 0 N), mem_rowFrom (fun a : Nat => a ≤ N) (g i) (fun j => hg i j) N 0⟩) N 0 r hr

section
variable {R : Type} (F : FFData R)

/-- **Length of the L′ prefix for the tables of F.** -/
theorem len_preF (t q : Nat) (g : List Bool) (K : Nat) (A : List Nat) (bs : List Bool)
    (hA : A.length ≤ F.els.length) (hAe : ∀ a, a ∈ A → a ≤ F.els.length) :
    (preI t F.els.length (tabL (addI F) F.els.length) (tabL (mulI F) F.els.length) (enc F F.K.zero) (enc F F.K.one) q
      g K A bs).length ≤
      (2 * t + 2) + (2 * F.els.length + 2) + 2 * ((F.els.length + 1) * ((F.els.length + 1) * (2 * F.els.length + 2))) +
        2 * (2 * F.els.length + 2) + (2 * q + 2) + (2 * g.length + 2) + (2 * K + 2) +
        (F.els.length + 1) * (2 * F.els.length + 2) + (2 * bs.length + 2) :=
  len_preI t F.els.length _ _ _ _ q g K A bs
    (Nat.le_of_eq (len_tabL _ _)) (tab_ok _ _ (fun i j => Nat.le_of_lt (addI_lt F i j)))
    (Nat.le_of_eq (len_tabL _ _)) (tab_ok _ _ (fun i j => Nat.le_of_lt (mulI_lt F i j)))
    (Nat.le_of_lt (enc_lt F _)) (Nat.le_of_lt (enc_lt F _)) hA hAe

end

end LibAccLEncF

#print axioms LibAccLEncF.mem_rowFrom
#print axioms LibAccLEncF.len_tabL
#print axioms LibAccLEncF.tab_ok
#print axioms LibAccLEncF.len_preF
