/-
  lib/acc/AccDsTightMod.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), 5' round 103: the leaf direct sum
  is tight for a MOD gate too. One MOD_m gate over the t shifted copies of a block formula F computes MOD_m of the t
  block values with at most t·lvO F leaves (ds_tight_mod), the MOD counterpart of AccDsTight.ds_tight. So an outer
  function that is a single AND, OR or MOD gate composes additively (A = t in KrwStep); round 102's open place
  KrwStep needs an outer function whose ACC0 formula cost is above t.
    cntAll, cnt_cps, ds_tight_mod
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccDsTight

namespace LibAccDsTightMod
open LibAccMagLocal LibAccDsTight LibAccMagDnf2 LibAccBinCnf Found.Pnp815

/-- the MOD_m count of the t block values of G (as cntO counts). -/
def cntAll (G : (Nat → Bool) → Bool) (b m : Nat) (x : Nat → Bool) : Nat → Nat
  | 0 => 0
  | i + 1 => match G (fun j => x (j + i * b)) with
    | true => wrapM m (cntAll G b m x i + 1)
    | false => cntAll G b m x i

theorem cnt_cps (O : List Bool → Bool) (F : OF) (b m : Nat) (x : Nat → Bool) :
    ∀ t, cntO O x m (cps F b t) = cntAll (fun y => evO O y F) b m x t
  | 0 => rfl
  | i + 1 => by
    show (match evO O x (LibAccSig3OF.subst (sh b i) F) with
      | true => wrapM m (cntO O x m (cps F b i) + 1)
      | false => cntO O x m (cps F b i)) =
      (match evO O (fun j => x (j + i * b)) F with
      | true => wrapM m (cntAll (fun y => evO O y F) b m x i + 1)
      | false => cntAll (fun y => evO O y F) b m x i)
    rw [LibAccSig3OF.ev_subst, cnt_cps O F b m x i]
    rfl

/-- **The direct sum is tight for MOD_m.** -/
theorem ds_tight_mod (O : List Bool → Bool) (F : OF) (b m t : Nat) :
    (∀ x, evO O x (.modG m (cps F b t)) = match cntAll (fun y => evO O y F) b m x t with
      | 0 => false
      | _ + 1 => true) ∧
    lvO (.modG m (cps F b t)) ≤ t * lvO F :=
  ⟨fun x => by
    show (match cntO O x m (cps F b t) with | 0 => false | _ + 1 => true) = _
    rw [cnt_cps O F b m x t], lv_cps F b t⟩

end LibAccDsTightMod

#print axioms LibAccDsTightMod.cnt_cps
#print axioms LibAccDsTightMod.ds_tight_mod
