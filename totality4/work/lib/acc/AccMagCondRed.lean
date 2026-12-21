/-
  lib/acc/AccMagCondRed.lean — T46 shared library, P vs NP cell 5' (work/PNP_MAG.md, attack t1 on tl_cross): the
  proof by contradiction with compression. Under the hypothesis Hyp (to be refuted, e.g. NP ⊆ ACC0):
    hT : Hyp → the magnification target L has an ACC0 formula of size ≤ sT, leaves ≤ lT (MMW contrapositive)
    hR : Hyp → a reduction NURed from the Williams target V to L by formulas of size ≤ Sr, depth ≤ Dr (cond_red:
         the reduction may use the hypothesis, e.g. easy witnesses, so its instances can be short)
    hV : no ACC0 formula of size ≤ sT + lT·Sr, depth ≤ dT + Dr computes V (the Williams lower bound)
  cond_contra concludes ¬ Hyp. The sizes only need sT + lT·Sr below the Williams bound, so the crossing tl_cross
  disappears when the reduction's instances are short; what remains is hR (cond_red).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMagWillReq

namespace LibAccMagCondRed
open Found.Pnp815 LibAccModelTr LibAccCompose LibAccMagWillReq

/-- **The compressed contradiction.** -/
theorem cond_contra (Hyp : Prop) (V L : (Nat → Bool) → Bool) (sT lT dT M Sr Dr : Nat)
    (hT : Hyp → ∃ f : AF, szA f ≤ sT ∧ lvA f ≤ lT ∧ dpA f ≤ dT ∧ ModLe M f ∧ ∀ y, evA y f = L y)
    (hR : Hyp → NURed V L Sr Dr M)
    (hV : ∀ f : AF, szA f ≤ sT + lT * Sr → dpA f ≤ dT + Dr → ModLe M f → ∃ x, evA x f ≠ V x) : ¬ Hyp :=
  fun hH => match hT hH with
  | ⟨f, hs, hl, hd, hm, hf⟩ => match will_req V L Sr Dr M sT lT dT (hR hH) hV f hs hl hd hm with
    | ⟨y, hy⟩ => hy (hf y)

/-- the same with the reduction's existence independent of the hypothesis (no compression): then the sizes must
    satisfy the crossing condition with instance-length-dependent sT. -/
theorem plain_contra (Hyp : Prop) (V L : (Nat → Bool) → Bool) (sT lT dT M Sr Dr : Nat)
    (hT : Hyp → ∃ f : AF, szA f ≤ sT ∧ lvA f ≤ lT ∧ dpA f ≤ dT ∧ ModLe M f ∧ ∀ y, evA y f = L y)
    (hR : NURed V L Sr Dr M)
    (hV : ∀ f : AF, szA f ≤ sT + lT * Sr → dpA f ≤ dT + Dr → ModLe M f → ∃ x, evA x f ≠ V x) : ¬ Hyp :=
  cond_contra Hyp V L sT lT dT M Sr Dr hT (fun _ => hR) hV

end LibAccMagCondRed

#print axioms LibAccMagCondRed.cond_contra
#print axioms LibAccMagCondRed.plain_contra
