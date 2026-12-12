/-
  ym/BdSign — T45C-g5 step c4: certified absolute bounds (BoundE.Bd) under negation and under a scale of either
  sign, for the bound of F · θF with F = xA + yB in the Cauchy–Schwarz step (coefficients of both signs).
    bd_neg       Bd A x ⇒ Bd A (−x)
    bd_scaleS    p ≥ 0, a = p or a = −p, Bd A x ⇒ Bd (p A) (a x)
  Lean 4 core only, no axioms.
-/
import ym.BoundE

namespace BdSign

open YMChain HaarE BoundE

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) {G : Type} {L : Nat} (H : HaarE K O G L)

theorem bd_neg (A : R) (x : H.A) (hx : Bd K O H A x) : Bd K O H A (H.neg x) := by
  constructor
  · refine H.cert_ext _ _ (fun c => ?_) hx.2
    ev_norm
    generalize H.ev x c = X
    lib_ring
  · refine H.cert_ext _ _ (fun c => ?_) hx.1
    ev_norm

theorem bd_scaleS (a p A : R) (x : H.A) (hp : O.le K.zero p) (hap : a = p ∨ a = K.neg p) (hx : Bd K O H A x) :
    Bd K O H (K.mul p A) (H.mul (H.const a) x) := by
  cases hap with
  | inl e => rw [e]; exact bd_scale K O H p A x hp hx
  | inr e =>
    have b := bd_neg K O H _ _ (bd_scale K O H p A x hp hx)
    refine bd_ext K O H _ _ _ (fun c => ?_) b
    rw [e]
    ev_norm
    generalize H.ev x c = X
    lib_ring

end BdSign

#print axioms BdSign.bd_neg
#print axioms BdSign.bd_scaleS
