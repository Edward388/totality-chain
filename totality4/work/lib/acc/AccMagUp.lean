/-
  lib/acc/AccMagUp.lean — T46 shared library, P vs NP cell 5' (work/PNP_MAG.md): a local oracle upper bound is an
  ordinary upper bound up to the Shannon factor. UpLoc' L S d l: some oracle formula with size + leaves ≤ S, oracle
  depth ≤ d (the adaptivity a of CHOPRS Def 11) and fan-in ≤ l computes L with some oracle.
    up_of_loc    UpLoc' L S d l ⇒ some ordinary formula of size ≤ (5·2^l)^d·S computes L
    no_lb_above  UpLoc' L S d l ⇒ ¬ LB L ((5·2^l)^d·S)
  So in a magnification frontier whose target has local oracle formulas (CHOPRS Prop 50: one oracle gate, d = 1,
  fan-in polylog) the target has ordinary formulas of size S·2^(O(polylog)); a lower bound that the frontier needs
  must lie in the window S < s < (5·2^l)^d·S.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMagDnf2

namespace LibAccMagUp
open Found.Pnp815 LibAccMagLocal LibAccMagDnf LibAccMagDnf2

def UpLoc' (L : (Nat → Bool) → Bool) (S d l : Nat) : Prop :=
  ∃ O : List Bool → Bool, ∃ g : OF, szO g + lvO g ≤ S ∧ odO g ≤ d ∧ fiO g ≤ l ∧ ∀ x, evO O x g = L x

/-- **A local oracle upper bound gives an ordinary upper bound.** -/
theorem up_of_loc (L : (Nat → Bool) → Bool) (S d l : Nat) (h : UpLoc' L S d l) :
    ∃ f : AF, szA f ≤ (5 * 2 ^ l) ^ d * S ∧ ∀ x, evA x f = L x :=
  match h with
  | ⟨O, g, hS, hd, hl, hg⟩ =>
    ⟨tr O g, Nat.le_trans (sz_tr O l g hl) (Nat.mul_le_mul (pw_mono (one_le_W l) hd) hS),
     fun x => (ev_tr O x g).trans (hg x)⟩

/-- **No ordinary lower bound at or above the Shannon factor.** -/
theorem no_lb_above (L : (Nat → Bool) → Bool) (S d l : Nat) (h : UpLoc' L S d l) : ¬ LB L ((5 * 2 ^ l) ^ d * S) :=
  fun hB => match up_of_loc L S d l h with
  | ⟨f, hf, hx⟩ => match hB f hf with
    | ⟨x, hne⟩ => hne (hx x)

end LibAccMagUp

#print axioms LibAccMagUp.up_of_loc
#print axioms LibAccMagUp.no_lb_above
