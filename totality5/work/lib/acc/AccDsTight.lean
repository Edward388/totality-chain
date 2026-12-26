/-
  lib/acc/AccDsTight.lean — T46 shared library, P vs NP cell 5' (round 70): the leaf direct sum is tight for AND.
  For any oracle formula F reading one block of b bits, the AND of its t shifted copies (block i reads bits
  i·b … i·b + b − 1) is computed by one AND gate over the copies with at most t·lvO F leaves (ds_tight). With
  AccDsLeaves.ds_leaves this pins L(AND_t ∘ g) = t·L(g) exactly: AND/OR composition only adds, so any exponent gain
  from composition (round 63) must come from an outer function whose ACC0 formula cost is above t (W20 for MAJ).
    sh, cps, andAll        shifted copies and their meaning
    ev_cps, lv_cps         evaluation and leaves of the copies
    ds_tight               the upper bound
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSig3OF

namespace LibAccDsTight
open LibAccMagLocal LibAccMagDnf2 LibAccBinCnf

def sh (b i : Nat) (j : Nat) : Bool ⊕ Nat := .inr (j + i * b)

def cps (F : OF) (b : Nat) : Nat → OFL
  | 0 => .nil
  | i + 1 => .cons (LibAccSig3OF.subst (sh b i) F) (cps F b i)

def andAll (G : (Nat → Bool) → Bool) (b : Nat) (x : Nat → Bool) : Nat → Bool
  | 0 => true
  | i + 1 => G (fun j => x (j + i * b)) && andAll G b x i

theorem ev_cps (O : List Bool → Bool) (F : OF) (b : Nat) (x : Nat → Bool) :
    ∀ t, allO O x (cps F b t) = andAll (fun y => evO O y F) b x t
  | 0 => rfl
  | i + 1 => by
    show (evO O x (LibAccSig3OF.subst (sh b i) F) && allO O x (cps F b i)) =
      (evO O (fun j => x (j + i * b)) F && andAll (fun y => evO O y F) b x i)
    rw [LibAccSig3OF.ev_subst, ev_cps O F b x i]; rfl

theorem lv_cps (F : OF) (b : Nat) : ∀ t, lvOL (cps F b t) ≤ t * lvO F
  | 0 => Nat.le_of_eq (Nat.zero_mul _).symm
  | i + 1 => by
    show lvO (LibAccSig3OF.subst (sh b i) F) + lvOL (cps F b i) ≤ (i + 1) * lvO F
    rw [Nat.succ_mul, Nat.add_comm (i * lvO F)]
    exact Nat.add_le_add (LibAccSig3OF.lv_subst _ F) (lv_cps F b i)

/-- **The direct sum is tight for AND.** One AND gate over the shifted copies computes the AND of t blocks with at
    most t times the leaves of F. -/
theorem ds_tight (O : List Bool → Bool) (F : OF) (b t : Nat) :
    (∀ x, evO O x (.andG (cps F b t)) = andAll (fun y => evO O y F) b x t) ∧
    lvO (.andG (cps F b t)) ≤ t * lvO F :=
  ⟨fun x => ev_cps O F b x t, lv_cps F b t⟩

end LibAccDsTight

#print axioms LibAccDsTight.ev_cps
#print axioms LibAccDsTight.lv_cps
#print axioms LibAccDsTight.ds_tight
