/-
  T330 piece 3538. found/Pnp3538 -- chain 3, step c5d-13z: the value bound of the moduli term ffMsT.
  ffMsT (Pnp3342) is msOfT applied to the layer list glT, its bound list bdOfT, the start depth numT 1 and the seed
  count ffST. The start depth is 1 (den_numT), so the positivity hypothesis pD of vb_msOfX (Pnp3537) holds, and numT 1
  is value bounded once 8 <= V (vb_numT, Pnp3405). So ffMsT is value bounded under the remaining hypotheses of
  vb_msOfX on the values of glT, bdOfT and ffST (vb_ffMsT).
    * vb_ffMsT.
  CIC dependence: none.
-/
import found.Pnp3537
import found.Pnp3342
import found.Pnp3405
namespace Found.Pnp3538
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp3001 (VB)
open Found.Pnp3046 (numT den_numT)
open Found.Pnp3306 (glTy)
open Found.Pnp3307 (bdOfT)
open Found.Pnp3310 (vTy)
open Found.Pnp3514 (tlN dnS)
open Found.Pnp3516 (hdL)
open Found.Pnp3518 (HdOk)
open Found.Pnp3342 (glT ffST ffMsT)
variable {G : List Ty}

/-- **the moduli term ffMsT is value bounded.** -/
theorem vb_ffMsT (n R : Tm G .nat) (psL : Tm G (.list .nat)) (fac : Nat -> List (Nat × Nat)) (M : Nat)
    (kd B Lm : Tm G .nat) (ST : Tm G (.list vTy)) (bits : Tm G (.list .bool))
    (Mb V P X : Nat) (h3 : 3 * (6 * Mb + 2) + 2 <= V) (h8 : 8 <= V)
    (hS : Found.Pnp3486.stc Mb <= V) (h3M : 3 <= Mb) (r : Env G)
    (hG : VB V (glT n R psL fac M kd B Lm bits) r)
    (hB : VB V (bdOfT (glT n R psL fac M kd B Lm bits) (Found.Pnp3046.meT (Found.Pnp3046.tabE fac M) bits)) r)
    (hN : VB V (ffST n R psL fac M kd B Lm ST bits) r)
    (h1 : 1 <= X)
    (xG : (cV (vc (.list glTy) (den (glT n R psL fac M kd B Lm bits) r))).length <= X)
    (xB : (cV (vc (.list (.prod .nat .nat))
      (den (bdOfT (glT n R psL fac M kd B Lm bits) (Found.Pnp3046.meT (Found.Pnp3046.tabE fac M) bits)) r))).length <= X)
    (xM : Mb <= X) (xJ : (den (glT n R psL fac M kd B Lm bits) r).length <= X)
    (hX : 64 * (X * X) <= V) (h20 : 20 <= V)
    (pN : Nat.le 1 (den (ffST n R psL fac M kd B Lm ST bits) r))
    (hH : HdOk (den (bdOfT (glT n R psL fac M kd B Lm bits) (Found.Pnp3046.meT (Found.Pnp3046.tabE fac M) bits)) r) 1
      (den (ffST n R psL fac M kd B Lm ST bits) r) (den (glT n R psL fac M kd B Lm bits) r).length)
    (hK : forall j, j < (den (glT n R psL fac M kd B Lm bits) r).length ->
      Nat.succ (hdL (tlN j (den (glT n R psL fac M kd B Lm bits) r))).2.1 <= P)
    (hDJ : (dnS (den (bdOfT (glT n R psL fac M kd B Lm bits) (Found.Pnp3046.meT (Found.Pnp3046.tabE fac M) bits)) r) 1
      (den (ffST n R psL fac M kd B Lm ST bits) r) (den (glT n R psL fac M kd B Lm bits) r).length).2.1 <= Mb)
    (hNJ : 16 * (dnS (den (bdOfT (glT n R psL fac M kd B Lm bits) (Found.Pnp3046.meT (Found.Pnp3046.tabE fac M) bits)) r) 1
      (den (ffST n R psL fac M kd B Lm ST bits) r) (den (glT n R psL fac M kd B Lm bits) r).length).2.2 + 4 <= Mb)
    (hP : LibAccEvalI.sqNat P (LibAccDepth2.depth2 (dnS (den (bdOfT (glT n R psL fac M kd B Lm bits)
      (Found.Pnp3046.meT (Found.Pnp3046.tabE fac M) bits)) r) 1
      (den (ffST n R psL fac M kd B Lm ST bits) r) (den (glT n R psL fac M kd B Lm bits) r).length).2.2) <= Mb) :
    VB V (ffMsT n R psL fac M kd B Lm ST bits) r :=
  Found.Pnp3537.vb_msOfX Mb V P X h3 h8 hS h3M _ _ (numT 1) _ r hG hB
    (Found.Pnp3405.vb_numT V r 1 (Nat.le_trans (Nat.le_of_eq rfl) h8)) hN h1 xG xB xM xJ hX h20
    (Nat.le_refl 1) pN hH hK hDJ hNJ hP

end Found.Pnp3538

#print axioms Found.Pnp3538.vb_ffMsT
