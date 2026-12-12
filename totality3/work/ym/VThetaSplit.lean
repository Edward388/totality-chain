/-
  ym/VThetaSplit — T45, G56e-4b5f (a), large L, pair route (4b5f-6e, step e4): the folded sum A_L as theta part + tail.
  For any f : Nat → R (f(d) = (M² − d²)Z^{d²} gives VXL.AL), with S_σ = AltSplit.Sm and τ = VTauPair.tau:
      alt_Sm      2·Alt_{L+1}(f) − f(0) = S_L(f)
      Sm_split    S_{L+1+n}(f) = S_L(f) + 2·s_{L+1}·Alt_{n+1}(k ↦ f(L+1+k))
      fold_theta  Σ_{k ≤ L} [f(|2k − L|) − f(|2k − L − 1|)] = s_L·S_{L+1+n}(f) + τ_{L+1}(f; n)      (every n)
  Lean 4 core only, no axioms.
-/
import ym.VAltF
import ym.VTauPair
import ym.TripleA

namespace VThetaSplit

open DetChain SU2Char QBinom

variable {R : Type} (K : CRing R)

theorem alt_Sm (f : Nat → R) (L : Nat) :
    K.add (K.add (BooleAlt.alt K f (L + 1)) (BooleAlt.alt K f (L + 1))) (K.neg (f 0)) = AltSplit.Sm K f L := by
  unfold BooleAlt.alt AltSplit.Sm
  rw [QBinom.sumN_shift, show AltSplit.sgn K 0 = K.one from rfl]
  generalize sumN K (fun k => K.mul (AltSplit.sgn K (k + 1)) (f (k + 1))) L = S
  generalize f 0 = a
  lib_ring

theorem Sm_split (f : Nat → R) (L n : Nat) :
    AltSplit.Sm K f (L + 1 + n)
      = K.add (AltSplit.Sm K f L)
          (K.mul (K.add K.one K.one) (K.mul (AltSplit.sgn K (L + 1)) (BooleAlt.alt K (fun k => f (L + 1 + k)) (n + 1)))) := by
  have hs : sumN K (fun k => K.mul (AltSplit.sgn K (L + k + 1)) (f (L + k + 1))) (n + 1)
      = K.mul (AltSplit.sgn K (L + 1)) (BooleAlt.alt K (fun k => f (L + 1 + k)) (n + 1)) := by
    unfold BooleAlt.alt
    rw [← sumN_mul]
    apply sumN_ext
    intro k
    try dsimp only
    rw [show L + k + 1 = L + 1 + k by lib_nat]
    unfold AltSplit.sgn
    rw [GKS.pwR_add K (K.neg K.one) (L + 1) k]
    generalize LinkIntegral.pwR K (K.neg K.one) (L + 1) = p
    generalize LinkIntegral.pwR K (K.neg K.one) k = q
    generalize f (L + 1 + k) = x
    lib_ring
  unfold AltSplit.Sm
  rw [show L + 1 + n = L + (n + 1) by lib_nat, TripleA.sumN_split K _ L (n + 1), hs]
  generalize sumN K (fun d => K.mul (AltSplit.sgn K (d + 1)) (f (d + 1))) L = S
  generalize K.mul (AltSplit.sgn K (L + 1)) (BooleAlt.alt K (fun k => f (L + 1 + k)) (n + 1)) = T
  generalize f 0 = a
  lib_ring

theorem sq_trick (s A S f1 : R) (hs : K.mul s s = K.one) :
    K.add (K.mul s S) (K.neg f1)
      = K.add (K.mul s (K.add S (K.mul (K.add K.one K.one) (K.mul (K.neg s) A)))) (K.add (K.add A A) (K.neg f1)) := by
  have e : K.mul s (K.add S (K.mul (K.add K.one K.one) (K.mul (K.neg s) A)))
      = K.add (K.mul s S) (K.neg (K.mul (K.mul s s) (K.add A A))) := by lib_ring
  rw [e, hs]
  lib_ring

/-- **the folded sum = theta part + truncated tail** -/
theorem fold_theta (f : Nat → R) (L n : Nat) :
    QBinom.sumN K (fun k => K.add (f (CgSplit.dist (2 * k) L)) (K.neg (f (CgSplit.dist (2 * k) (L + 1))))) (L + 1)
      = K.add (K.mul (AltSplit.sgn K L) (AltSplit.Sm K f (L + 1 + n))) (VTauPair.tau K f (L + 1) n) := by
  rw [VAltF.fold_alt, alt_Sm, Sm_split, AltSplit.sgn_succ]
  unfold VTauPair.tau
  exact sq_trick K _ _ _ _ (AltSplit.sgn_sq K L)

end VThetaSplit

#print axioms VThetaSplit.alt_Sm
#print axioms VThetaSplit.Sm_split
#print axioms VThetaSplit.sq_trick
#print axioms VThetaSplit.fold_theta
