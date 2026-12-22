/-
  lib/acc/AccFoldAuto.lean — T46 shared library, P vs NP cell 5' (round 34, step (c') of the conversion Conv): the
  generic fold of AccFoldGen with the amplification depth chosen at each step from the current norm,
  j = depth2 (norm r) (doubly logarithmic, as in AccFold2), so the norm condition holds by construction. The depth
  stored in a layer is ignored, so the side-by-side layers of AccSeedPar can be used directly.
    foldAu           the folded polynomial and the moduli m^(2^j) (top first)
    ReadsM           AccFoldGen.Reads with every modulus at least 2
    foldAu_value     evalI r w = nest (moduli) (evalI (folded) (botG w Ls))
    par_value        the same for the side-by-side layers of all seeds (AccSeedPar), from the per-seed Reads
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSeedTop

namespace LibAccFoldAuto
open LibAccEvalI LibAccBMod LibAccFoldI LibAccSubstI LibAccDepthSeed LibAccFoldStep LibAccFoldGen LibAccDepth2

def foldAu : List LayG → PolI → PolI × List Nat
  | [], r => (r, [])
  | (m, _, Q, _) :: Ls, r =>
    ((foldAu Ls (substI (fun i => ampI (depth2 (norm r)) (Q i)) r)).1,
     sqNat m (depth2 (norm r)) :: (foldAu Ls (substI (fun i => ampI (depth2 (norm r)) (Q i)) r)).2)

def ReadsM (w : Nat → Int) : List LayG → Prop
  | [] => True
  | (m, _, Q, p) :: Ls => 2 ≤ m ∧ (∀ i, bmod m (evalI (Q i) p) = w i ∧ (w i = 0 ∨ w i = 1)) ∧ ReadsM p Ls

/-- **The self-tuning fold reads the top values.** -/
theorem foldAu_value : ∀ (Ls : List LayG) (w : Nat → Int) (r : PolI), ReadsM w Ls →
    evalI r w = nest (foldAu Ls r).2 (evalI (foldAu Ls r).1 (botG w Ls))
  | [], _, _, _ => rfl
  | (m, j0, Q, p) :: Ls, w, r, ⟨hm, hq, hR⟩ => by
    have h01 : ∀ i, bmod m (evalI (Q i) p) = 0 ∨ bmod m (evalI (Q i) p) = 1 := fun i => by
      rw [(hq i).1]; exact (hq i).2
    have hN : 2 * norm r < sqNat m (depth2 (norm r)) := fold_depth2 hm (norm r)
    have hs := fold_stepI (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hm) (depth2 (norm r)) Q p h01 r hN
    have e : evalI r w = evalI r (fun i => bmod m (evalI (Q i) p)) := evalI_congr (fun i => ((hq i).1).symm) r
    have ih := foldAu_value Ls p (substI (fun i => ampI (depth2 (norm r)) (Q i)) r) hR
    show evalI r w = bmod (sqNat m (depth2 (norm r)))
      (nest (foldAu Ls (substI (fun i => ampI (depth2 (norm r)) (Q i)) r)).2
        (evalI (foldAu Ls (substI (fun i => ampI (depth2 (norm r)) (Q i)) r)).1 (botG p Ls)))
    rw [e, ← hs, ih]

def AllM2 : List LayG → Prop
  | [] => True
  | (m, _, _, _) :: Ls => 2 ≤ m ∧ AllM2 Ls

theorem readsM_of : ∀ (Ls : List LayG) (w : Nat → Int), Reads w Ls → AllM2 Ls → ReadsM w Ls
  | [], _, _, _ => trivial
  | (_, _, _, p) :: Ls, _, ⟨_, hq, hR⟩, ⟨hm, hA⟩ => ⟨hm, hq, readsM_of Ls p hR hA⟩

def ShM2 : List (Nat × Nat) → Prop
  | [] => True
  | (m, _) :: sh => 2 ≤ m ∧ ShM2 sh

theorem allM2_parL (W : Nat) : ∀ (sh : List (Nat × Nat)) (f : Nat → List LayG), ShM2 sh → AllM2 (LibAccSeedPar.parL W sh f)
  | [], _, _ => trivial
  | (_, _) :: sh, _, ⟨hm, hs⟩ => ⟨hm, allM2_parL W sh _ hs⟩

/-- **All seeds side by side, folded once.** -/
theorem par_value (W : Nat) (hW : 0 < W) (sh : List (Nat × Nat)) (hsh : ShM2 sh) (f : Nat → List LayG)
    (w : Nat → Nat → Int) (hS : ∀ σ, LibAccSeedPar.Shape W sh (f σ)) (hR : ∀ σ, Reads (w σ) (f σ)) (r : PolI) :
    evalI r (LibAccSeedPar.parP W w) = nest (foldAu (LibAccSeedPar.parL W sh f) r).2
      (evalI (foldAu (LibAccSeedPar.parL W sh f) r).1 (botG (LibAccSeedPar.parP W w) (LibAccSeedPar.parL W sh f))) :=
  foldAu_value _ _ r (readsM_of _ _ (LibAccSeedPar.reads_par W hW sh f w hS hR) (allM2_parL W sh f hsh))

end LibAccFoldAuto

#print axioms LibAccFoldAuto.foldAu_value
#print axioms LibAccFoldAuto.readsM_of
#print axioms LibAccFoldAuto.allM2_parL
#print axioms LibAccFoldAuto.par_value
