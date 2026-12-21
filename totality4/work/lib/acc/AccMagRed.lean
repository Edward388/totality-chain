/-
  lib/acc/AccMagRed.lean — T46 shared library, P vs NP cell 5' (work/PNP_MAG.md, CHOPRS "lower bounds through
  reductions"): a lower bound for a hard language Ld transfers to a target problem Q through a reduction computed by
  small ACC0 formulas. The reduction is given by formulas r j (bit j of R x); Ld x = Q (R x) at every x.
    red_lb   if no formula of size ≤ sQ + lvQ·Sr, depth ≤ dQ + Dr, modulus ≤ M computes Ld, then no formula of size
             ≤ sQ, leaves ≤ lvQ, depth ≤ dQ, modulus ≤ M computes Q on the images of the reduction
  (the image is the assignment j ↦ evA x (r j); a formula for Q composes with the reduction by substitution).
  With the cell-3 lower bound (NQP ⊄ ACC0, 5's chain) as the hypothesis, this is the exact statement of what a
  reduction must achieve: Sr, Dr small enough that sQ + lvQ·Sr stays below the cell-3 size bound for sQ = N^(1+ε).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccCompose

namespace LibAccMagRed
open Found.Pnp815 LibAccModelTr LibAccCompose

/-- **Lower bounds transfer through small ACC0 reductions.** -/
theorem red_lb (Ld : (Nat → Bool) → Bool) (Q : (Nat → Bool) → Bool) (r : Nat → AF) (Sr Dr M sQ lvQ dQ : Nat)
    (hS : ∀ j, szA (r j) ≤ Sr) (hD : ∀ j, dpA (r j) ≤ Dr) (hM : ∀ j, ModLe M (r j))
    (hred : ∀ x, Ld x = Q (fun j => evA x (r j)))
    (h : ∀ f : AF, szA f ≤ sQ + lvQ * Sr → dpA f ≤ dQ + Dr → ModLe M f → ∃ x, evA x f ≠ Ld x) :
    ∀ f : AF, szA f ≤ sQ → lvA f ≤ lvQ → dpA f ≤ dQ → ModLe M f →
      ∃ x, evA (fun j => evA x (r j)) f ≠ Q (fun j => evA x (r j)) :=
  fun f hs hl hd hm =>
    match h (substA r f)
        (Nat.le_trans (sz_sub r Sr hS f) (Nat.add_le_add hs (Nat.mul_le_mul_right Sr hl)))
        (Nat.le_trans (dp_sub r Dr hD f) (Nat.add_le_add_right hd Dr)) (mod_sub r M hM f hm) with
    | ⟨x, hx⟩ => ⟨x, fun e => hx ((ev_sub r x f).trans (e.trans (hred x).symm))⟩

end LibAccMagRed

#print axioms LibAccMagRed.red_lb
