/-
  lib/acc/AccMagFork.lean — T46 shared library, P vs NP cell 5' (work/PNP_MAG.md "last link"): paths 1 and 2 meet
  at one fork for the Williams target family W (W n the target at length n).
    NoLocWV, NoUpWV        window E (AccMagFix oracle formulas, ACC0 class): every oracle fails / no local upper bound
    path1_fork             path 1: restriction-closed hardness at every length (ClosedHard) gives NoLocWV
    noLocV_noUp            NoLocWV gives NoUpWV
    path2_fork             path 2: NoLocW (AccMagLocW, oracle fan-in l n) gives no local upper bound at any length and
                           ¬ LocW
    LastLink               NoLocW W S l ∧ NoLocWV W S lv d M w   — the one fork both paths need
    last_link_up           LastLink ⇒ no local upper bound in either model at any length
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMagLocE
import lib.acc.AccMagLocW

namespace LibAccMagFork
open Found.Pnp815 LibAccMagLocal LibAccMagFix LibAccMagLocE LibAccMagLocW

def NoLocWV (W : Nat → (Nat → Bool) → Bool) (S lv d M w : Nat → Nat) : Prop :=
  ∀ n, LBlocVA (W n) (S n) (lv n) (d n) (M n) (w n)

def NoUpWV (W : Nat → (Nat → Bool) → Bool) (S lv d M w : Nat → Nat) : Prop :=
  ∀ n, ¬ UpLocVA (W n) (S n) (lv n) (d n) (M n) (w n)

theorem path1_fork (W : Nat → (Nat → Bool) → Bool) (S lv d M w : Nat → Nat)
    (h : ∀ n, ClosedHard (W n) (S n) (lv n) (d n) (M n) (w n)) : NoLocWV W S lv d M w :=
  fun n => loc_E _ _ _ _ _ _ (h n)

theorem noLocV_noUp (W : Nat → (Nat → Bool) → Bool) (S lv d M w : Nat → Nat) (h : NoLocWV W S lv d M w) :
    NoUpWV W S lv d M w := fun n hU =>
  match hU with
  | ⟨O, g, h1, h2, h3, h4, h5, h6⟩ => match h n O g h1 h2 h3 h4 h5 with
    | ⟨x, hx⟩ => hx (h6 x)

theorem path2_fork (W : Nat → (Nat → Bool) → Bool) (S l : Nat → Nat) (h : NoLocW W S l) :
    (∀ n, ¬ UpLoc (W n) (S n) (l n)) ∧ ¬ LocW W S l :=
  ⟨fun n hU => barrier (W n) (S n) (l n) hU (h n), fork_excl W S l h⟩

/-- **The last link of cell 5'.** -/
def LastLink (W : Nat → (Nat → Bool) → Bool) (S l lv d M w : Nat → Nat) : Prop :=
  NoLocW W S l ∧ NoLocWV W S lv d M w

theorem last_link_up (W : Nat → (Nat → Bool) → Bool) (S l lv d M w : Nat → Nat) (h : LastLink W S l lv d M w) :
    (∀ n, ¬ UpLoc (W n) (S n) (l n)) ∧ NoUpWV W S lv d M w :=
  ⟨(path2_fork W S l h.1).1, noLocV_noUp W S lv d M w h.2⟩

end LibAccMagFork

#print axioms LibAccMagFork.path1_fork
#print axioms LibAccMagFork.noLocV_noUp
#print axioms LibAccMagFork.path2_fork
#print axioms LibAccMagFork.last_link_up
