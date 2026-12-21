/-
  lib/acc/AccMagGood.lean — T46 shared library, P vs NP cell 5' (work/PNP_MAG.md "last link", the side that helps).
  The reduction route (AccMagCor51) opens only when the starting lower bound does not localize; the cleanest way is a
  target that is hard for ordinary formulas and still has local oracle formulas.
    Good L S d l T     L has a local oracle formula (size + leaves ≤ S, oracle depth ≤ d, fan-in ≤ l: UpLoc' of
                       AccMagUp) and no ordinary formula of size ≤ T computes L
    lb_mono_s          LB L T ⇒ LB L s for s ≤ T
    up_of_up'          UpLoc' L S d l ⇒ UpLoc L S l
    good_noloc         Good ⇒ ¬ LBloc L S l          (the lower bound for L does not localize)
    good_window        Good ⇒ T < (5·2^l)^d·S       (the size window: hardness only up to the Shannon factor)
    GoodW, goodW_not   for a family: Good infinitely often ⇒ ¬ NoLocW  (the helpful side of the fork)
  Window E (d = 1, l polylog): Good needs T < 5·2^l·S, so the Williams bound used must stay below S·2^(O(polylog)) at
  the target; MMW window (l = N^(2/c)): the constraint T < 5^d·2^(l·d)·S is void for polynomial T.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMagUp
import lib.acc.AccMagLocW

namespace LibAccMagGood
open Found.Pnp815 LibAccMagLocal LibAccMagDnf2 LibAccMagUp LibAccMagLocW

def Good (L : (Nat → Bool) → Bool) (S d l T : Nat) : Prop := UpLoc' L S d l ∧ LB L T

theorem lb_mono_s (L : (Nat → Bool) → Bool) {s T : Nat} (hs : s ≤ T) (h : LB L T) : LB L s :=
  fun f hf => h f (Nat.le_trans hf hs)

theorem up_of_up' (L : (Nat → Bool) → Bool) (S d l : Nat) (h : UpLoc' L S d l) : UpLoc L S l :=
  match h with
  | ⟨O, g, hS, _, hl, hg⟩ => ⟨O, g, Nat.le_trans (Nat.le_add_right _ _) hS, hl, hg⟩

/-- **A Good target's lower bound does not localize.** -/
theorem good_noloc (L : (Nat → Bool) → Bool) (S d l T : Nat) (h : Good L S d l T) : ¬ LBloc L S l :=
  barrier L S l (up_of_up' L S d l h.1)

/-- **The size window of a Good target.** -/
theorem good_window (L : (Nat → Bool) → Bool) (S d l T : Nat) (h : Good L S d l T) : T < (5 * 2 ^ l) ^ d * S :=
  match Nat.lt_or_ge T ((5 * 2 ^ l) ^ d * S) with
  | Or.inl hl => hl
  | Or.inr hg => absurd (lb_mono_s L hg h.2) (no_lb_above L S d l h.1)

/-- Good at infinitely many lengths. -/
def GoodW (W : Nat → (Nat → Bool) → Bool) (S d l T : Nat → Nat) : Prop :=
  ∀ N, ∃ n, N ≤ n ∧ Good (W n) (S n) (d n) (l n) (T n)

/-- **The helpful side excludes NoLocW.** -/
theorem goodW_not (W : Nat → (Nat → Bool) → Bool) (S d l T : Nat → Nat) (h : GoodW W S d l T) : ¬ NoLocW W S l :=
  fork_excl W S l |> fun hx hn => hx hn (fun N => match h N with
    | ⟨n, hn', hg⟩ => ⟨n, hn', up_of_up' _ _ _ _ hg.1⟩)

end LibAccMagGood

#print axioms LibAccMagGood.lb_mono_s
#print axioms LibAccMagGood.up_of_up'
#print axioms LibAccMagGood.good_noloc
#print axioms LibAccMagGood.good_window
#print axioms LibAccMagGood.goodW_not
