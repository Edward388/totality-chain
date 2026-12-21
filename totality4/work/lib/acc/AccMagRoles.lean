/-
  lib/acc/AccMagRoles.lean — T46 shared library, P vs NP cell 5' (work/PNP_MAG.md, last link): which language's
  lower bound must avoid localization, and what the padded Williams target gives.
    mag_target_noloc   if an oracle formula R with oracle Q (MMW Thm 1.1: Q = Σ3SAT) computes the magnification
                       target Ld, then Ld has no localized lower bound at the size and wire count of R
                       (LBlocV of AccMagFix fails). So the lower bound that must not localize (CHOPRS Cor 51,
                       AccMagCor51.cor51 with Ld the source of R) is the lower bound for the magnification target
                       Ld (search-MCSP), not for the Williams target.
    pad_gives_nothing  a Good padded target W says nothing about a magnification target: for every W there is a
                       target with a one-gate local formula and a size-1 ordinary formula (no lower bound at all)
    red_lb_all         the only bridge: an ACC0 reduction r from W to Ld (AccMagRed.red_lb) moves ACC0 hardness of W
                       at size sQ + lvQ·Sr to hardness of Ld at size sQ on all inputs
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMagPadGood
import lib.acc.AccMagFix
import lib.acc.AccMagRed

namespace LibAccMagRoles
open Found.Pnp815 LibAccMagLocal LibAccMagFix LibAccMagGood LibAccModelTr LibAccCompose

/-- **The magnification target's lower bound is the one that cannot localize.** -/
theorem mag_target_noloc (Ld : (Nat → Bool) → Bool) (Q : List Bool → Bool) (R : OV) (hR : ∀ x, evV Q x R = Ld x)
    (s w : Nat) (hs : szV R ≤ s) (hw : wiV R ≤ w) : ¬ LBlocV Ld s w := fun hB =>
  match hB Q R hs hw with
  | ⟨x, hx⟩ => hx (hR x)

/-- **A Good padded target gives no lower bound for a magnification target by itself.** -/
theorem pad_gives_nothing (W : (Nat → Bool) → Bool) (S d l T : Nat) (_h : Good W S d l T) :
    ∃ Ld : (Nat → Bool) → Bool, (∃ Q : List Bool → Bool, ∃ R : OV, szV R ≤ 1 ∧ wiV R ≤ 0 ∧ ∀ x, evV Q x R = Ld x) ∧
      ¬ LB Ld 1 :=
  ⟨fun _ => false, ⟨fun _ => false, .orG .nil, Nat.le_refl 1, Nat.le_refl 0, fun _ => rfl⟩,
   fun hB => match hB (.orG .nil) (Nat.le_refl 1) with
     | ⟨_, hx⟩ => hx rfl⟩

/-- **The bridge: a small ACC0 reduction moves hardness from W to the target.** -/
theorem red_lb_all (W : (Nat → Bool) → Bool) (Ld : (Nat → Bool) → Bool) (r : Nat → AF) (Sr Dr M sQ lvQ dQ : Nat)
    (hS : ∀ j, szA (r j) ≤ Sr) (hD : ∀ j, dpA (r j) ≤ Dr) (hM : ∀ j, ModLe M (r j))
    (hred : ∀ x, W x = Ld (fun j => evA x (r j)))
    (h : ∀ f : AF, szA f ≤ sQ + lvQ * Sr → dpA f ≤ dQ + Dr → ModLe M f → ∃ x, evA x f ≠ W x) :
    ∀ f : AF, szA f ≤ sQ → lvA f ≤ lvQ → dpA f ≤ dQ → ModLe M f → ∃ y, evA y f ≠ Ld y :=
  fun f hs hl hd hm => match LibAccMagRed.red_lb W Ld r Sr Dr M sQ lvQ dQ hS hD hM hred h f hs hl hd hm with
  | ⟨_, hx⟩ => ⟨_, hx⟩

end LibAccMagRoles

#print axioms LibAccMagRoles.mag_target_noloc
#print axioms LibAccMagRoles.pad_gives_nothing
#print axioms LibAccMagRoles.red_lb_all
