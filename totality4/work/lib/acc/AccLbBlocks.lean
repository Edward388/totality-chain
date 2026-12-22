/-
  lib/acc/AccLbBlocks.lean — T46 shared library, P vs NP cell 5' (round 84): the block direct sum in the LB form of
  AccKrwCond. Split the variables into m blocks of size r; if fixing the variables outside block i (rhoB with
  constants z i) turns P into Q i, and every formula for Q i needs Lb i leaves, then every formula for P needs
  Σ_{i<m} Lb i leaves (lb_blocks; ds_leaves + ev_subst). With all Lb i = X this is m·X (lb_blocks_const): the
  additive KrwStep with A = m of round 78, now stated for any target. A larger factor needs a bound on one
  restriction above its own block size, as recorded in AccDsLeaves (ds_ceil).
    lb_blocks, lb_blocks_const
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccLbRestrict
import lib.acc.AccDsLeaves

namespace LibAccLbBlocks
open LibAccMagLocal LibAccMagDnf2 LibAccKrwCond LibAccSig3OF LibAccBinCnf LibAccDsLeaves LibAccNechED LibAccW5Sum

/-- **Block direct sum for LB.** -/
theorem lb_blocks (O : List Bool → Bool) (P : (Nat → Bool) → Bool) (Q : Nat → (Nat → Bool) → Bool)
    (r m : Nat) (z : Nat → Nat → Bool) (Lb : Nat → Nat)
    (hρ : ∀ i x, i < m → P (fun j => fillB x (rhoB (inBi r i) (z i) j)) = Q i x)
    (h : ∀ i, i < m → LB O (Q i) (Lb i)) : LB O P (sI Lb m) := fun G hG =>
  ds_leaves r m G z Lb (fun i hi => h i hi (subst (rhoB (inBi r i) (z i)) G) (fun x => by
    rw [ev_subst O _ x G, hG]
    exact hρ i x hi))

/-- **Equal block bounds.** -/
theorem lb_blocks_const (O : List Bool → Bool) (P : (Nat → Bool) → Bool) (Q : Nat → (Nat → Bool) → Bool)
    (r m : Nat) (z : Nat → Nat → Bool) (X : Nat)
    (hρ : ∀ i x, i < m → P (fun j => fillB x (rhoB (inBi r i) (z i) j)) = Q i x)
    (h : ∀ i, i < m → LB O (Q i) X) : LB O P (m * X) := by
  rw [← sI_const X m]
  exact lb_blocks O P Q r m z (fun _ => X) hρ h

end LibAccLbBlocks

#print axioms LibAccLbBlocks.lb_blocks
#print axioms LibAccLbBlocks.lb_blocks_const
