/-
  lib/acc/AccNatCoef.lean — T46 shared library, P vs NP cell 5' (round 34, step (d) of the conversion Conv in
  AccNofGoal): an integer polynomial over AND terms (AccEvalI.evalI) read modulo M at a 0/1 point is the natural-
  coefficient polynomial of its residues (AccBMod.emd) read modulo M; so negative coefficients cost nothing beyond
  replacing them by residues, and AccConvExpand applies.
    vB x i         the 0/1 integer value of variable i
    mon_vB         monI (vB x) T = [evT x T]
    natP M r       coefficients replaced by their residues modulo M
    eval_natP      evalI r (vB x) = valN x (natP M r) + M · t for some integer t
    emd_eval       emd M (evalI r (vB x)) = md M (valN x (natP M r))
    sumA_natP      the term count of the expansion is at most M · (number of terms)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSumSeeds

namespace LibAccNatCoef
open LibAccMagNof LibAccConvExpand LibAccEvalI LibAccBMod LibMod

def vB (x : Nat → Bool) (i : Nat) : Int := Int.ofNat (cond (x i) 1 0)

theorem mon_vB (x : Nat → Bool) : ∀ T : List Nat, monI (vB x) T = Int.ofNat (cond (evT x T) 1 0)
  | [] => rfl
  | i :: T => by
    show vB x i * monI (vB x) T = Int.ofNat (cond (x i && evT x T) 1 0)
    rw [mon_vB x T]
    unfold vB
    cases x i <;> cases evT x T <;> rfl

def natP (M : Nat) : List (Int × List Nat) → List (Nat × List Nat)
  | [] => []
  | (c, T) :: r => (emd M c, T) :: natP M r

theorem eval_natP (M : Nat) (hM : 0 < M) (x : Nat → Bool) :
    ∀ r, ∃ t : Int, evalI r (vB x) = Int.ofNat (valN x (natP M r)) + Int.ofNat M * t
  | [] => ⟨0, by show (0 : Int) = Int.ofNat 0 + Int.ofNat M * 0; lib_int⟩
  | (c, T) :: r => match eval_natP M hM x r with
    | ⟨t, ht⟩ => by
      refine ⟨eqt M c * Int.ofNat (cond (evT x T) 1 0) + t, ?_⟩
      show c * monI (vB x) T + evalI r (vB x) =
        Int.ofNat (valN x (natP M r) + emd M c * cond (evT x T) 1 0) + Int.ofNat M * (eqt M c * Int.ofNat (cond (evT x T) 1 0) + t)
      rw [mon_vB, ht]
      have hs := emd_spec hM c
      generalize eqt M c = q at hs ⊢
      generalize emd M c = e at hs ⊢
      generalize cond (evT x T) 1 0 = b
      generalize valN x (natP M r) = w
      rw [hs]
      show (Int.ofNat e + Int.ofNat M * q) * Int.ofNat b + (Int.ofNat w + Int.ofNat M * t) =
        (Int.ofNat w + Int.ofNat e * Int.ofNat b) + Int.ofNat M * (q * Int.ofNat b + t)
      lib_int

/-- **Integer polynomial mod M = natural residue polynomial mod M.** -/
theorem emd_eval (M : Nat) (hM : 0 < M) (x : Nat → Bool) (r : List (Int × List Nat)) :
    emd M (evalI r (vB x)) = md M (valN x (natP M r)) :=
  match eval_natP M hM x r with
  | ⟨t, ht⟩ => by rw [ht, emd_add_mul hM]; rfl

theorem sumA_natP (M : Nat) (hM : 0 < M) : ∀ r : List (Int × List Nat), sumA (natP M r) ≤ M * r.length
  | [] => Nat.zero_le _
  | (c, _) :: r => by
    show sumA (natP M r) + emd M c ≤ M * (r.length + 1)
    rw [Nat.mul_succ]
    exact Nat.add_le_add (sumA_natP M hM r) (Nat.le_of_lt (emd_lt hM c))

end LibAccNatCoef

#print axioms LibAccNatCoef.mon_vB
#print axioms LibAccNatCoef.eval_natP
#print axioms LibAccNatCoef.emd_eval
#print axioms LibAccNatCoef.sumA_natP
