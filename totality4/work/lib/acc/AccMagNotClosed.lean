/-
  lib/acc/AccMagNotClosed.lean — T46 shared library, P vs NP cell 5' (work/PNP_MAG.md, path 1 after window E): the
  place where path 1 survives window E, as a statement, and the first example of a target that is not
  restriction-closed.
    NotClosedAt L s lv d M w    some restriction of L fixing ≤ w positions has an ACC0 formula of size ≤ s + lv,
                                depth ≤ d + 1, moduli ≤ M  (the negation side of AccMagLocE.ClosedHard, constructive)
    notClosed_not               NotClosedAt → ¬ ClosedHard
    selL H                      the selector form x ↦ x 0 && H (x shifted by one)
    patch0                      fixing position 0 to false sets it to false
    sel_notClosed               selL H is NotClosedAt with one fixed position, for every H, with the constant
                                formula (size 1, depth 1): hardness of H does not make the target restriction-closed
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMagLocE

namespace LibAccMagNotClosed
open Found.Pnp815 LibAccMagRestr LibAccModelTr LibAccCompose LibAccMagLocE

/-- some restriction of L fixing ≤ w positions is easy for ACC0 one size class up. -/
def NotClosedAt (L : (Nat → Bool) → Bool) (s lv d M w : Nat) : Prop :=
  ∃ ps : List Nat, ps.length ≤ w ∧ ∃ z : Nat → Bool, ∃ f : AF, szA f ≤ s + lv ∧ dpA f ≤ d + 1 ∧ ModLe M f ∧
    ∀ x, evA x f = L (patch ps z x)

theorem notClosed_not (L : (Nat → Bool) → Bool) (s lv d M w : Nat) (h : NotClosedAt L s lv d M w) :
    ¬ ClosedHard L s lv d M w := fun hC =>
  match h with
  | ⟨ps, hp, z, f, h1, h2, h3, h4⟩ => match hC ps hp z f h1 h2 h3 with
    | ⟨x, hx⟩ => hx (h4 x)

/-- the selector form: the first variable gates H on the rest. -/
def selL (H : (Nat → Bool) → Bool) : (Nat → Bool) → Bool := fun x => x 0 && H (fun i => x (i + 1))

theorem patch0 (x : Nat → Bool) : patch [0] (fun _ => false) x 0 = false := rfl

/-- **The selector form is never restriction-closed.** -/
theorem sel_notClosed (H : (Nat → Bool) → Bool) (s lv d M : Nat) (hs : 1 ≤ s) : NotClosedAt (selL H) s lv d M 1 :=
  ⟨[0], Nat.le_refl 1, fun _ => false, .orG .nil, Nat.le_trans hs (Nat.le_add_right s lv),
    Nat.succ_le_succ (Nat.zero_le d), True.intro,
    fun x => by show false = (patch [0] (fun _ => false) x 0 && _); rw [patch0]; rfl⟩

end LibAccMagNotClosed

#print axioms LibAccMagNotClosed.notClosed_not
#print axioms LibAccMagNotClosed.patch0
#print axioms LibAccMagNotClosed.sel_notClosed
