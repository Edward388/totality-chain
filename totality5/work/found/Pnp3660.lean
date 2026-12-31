/-
  T330 piece 3660. found/Pnp3660 -- chain 3, step c5d-15n: the seed vectors with the per-layer front bound discharged.
  At a layer entry x of the layer list, the four arguments of frontAt (fA of Pnp3653) are the prime index x.2.1 and the
  outer e, B, t seen through the weakening. The index is a projection of the variable, which codes within the list
  (code_mem); the outer terms keep their value bounds (vb_ren with agree_wk1). With vb_tupT (Pnp3659) the tuple has
  value bound W, and with vb_frontAtQ (Pnp3658) frontAt has value bound W = WF (Mz Z) at every layer whose index is
  prime and whose sizes fit Z; so vb_vecsQ (Pnp3653) gives the seed vectors' value bound from per-layer numeric
  conditions only (vb_vecsQP).
    * vb_idx, vb_wk, vb_vecsQP.
  Lean 4 core only, proofs by hand, no axioms.
-/
import found.Pnp3659
import found.Pnp3658
import found.Pnp3653

namespace Found.Pnp3660
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp2987 (ren wk1 agree_wk1 den_wk1)
open Found.Pnp3001 (VB)
open Found.Pnp3215 (Mz)
open Found.Pnp3251 (WF)
open Found.Pnp3259 (EW envB)
open Found.Pnp3276 (envQ)
open Found.Pnp3306 (glTy)
open Found.Pnp3310 (vTy)
open Found.Pnp3347 (tupT frontAt qTy)
open Found.Pnp3653 (fA)

variable {G : List Ty}

/-- the prime index of a layer entry has value bound V when the entry codes within V. -/
theorem vb_idx (V : Nat) (x : Ty.D glTy) (r : Env G) (h : (cV (vc glTy x)).length <= V) :
    VB V (Tm.fst (Tm.snd (Tm.var (G := glTy :: G) .z))) (Env.cons x r) :=
  ⟨Nat.le_trans (Found.Pnp3404.cl x.2) (Nat.le_trans (Found.Pnp3404.cr x) h),
    Nat.le_trans (Found.Pnp3404.cr x) h, h⟩

theorem vb_wk {t : Ty} (V : Nat) (tm : Tm G t) (r : Env G) (x : Ty.D glTy) (h : VB V tm r) :
    VB V (ren tm (wk1 glTy)) (Env.cons x r) :=
  Found.Pnp3011.vb_ren V tm (wk1 glTy) r (Env.cons x r) (agree_wk1 glTy r x) h

/-- **the seed vectors' value bound from per-layer numeric conditions.** -/
theorem vb_vecsQP (Gt : Tm G (.list glTy)) (eT BT tT : Tm G .nat) (r : Env G) (e0 B0 t0 X N Z : Nat)
    (he0 : den eT r = e0) (hB0 : den BT r = B0) (ht0 : den tT r = t0)
    (hl : VB (WF (Mz Z)) Gt r) (he : VB (WF (Mz Z)) eT r) (hB : VB (WF (Mz Z)) BT r) (ht : VB (WF (Mz Z)) tT r)
    (hn : (cV (vc (.list vTy) ([] : Ty.D (.list vTy)))).length <= WF (Mz Z))
    (hp : forall x, List.Mem x (den Gt r) -> Nat.le 1 x.2.1 /\ LibZp.Prime1 x.2.1)
    (hX : forall x, List.Mem x (den Gt r) -> Nat.le (Nat.succ x.2.1) X /\ Nat.le (Nat.succ x.2.1) N)
    (h2 : Nat.le (e0 + 1) X) (h4 : Nat.le B0 X) (h5 : Nat.le t0 X) (hN2 : Nat.le (e0 + 1) N)
    (hZ : forall x, List.Mem x (den Gt r) -> (cV (envCode (envQ x.2.1 e0 B0 t0))).length <= Z)
    (h14 : envB (EW X N) 14 <= Z) (h8 : envB (EW X N) 8 <= Z)
    (hEK : forall x, List.Mem x (den Gt r) -> Nat.le (Nat.pow (Nat.succ x.2.1) (e0 + 1)) Z)
    (hK : forall x, List.Mem x (den Gt r) ->
      Nat.le (Nat.pow (Nat.mul (Nat.pow (Nat.succ x.2.1) (e0 + 1)) (Nat.pow (Nat.succ x.2.1) (e0 + 1))) t0) Z)
    (htc : forall x, List.Mem x (den Gt r) ->
      (cV (vc qTy (den (tupT (fA eT BT tT).1 (fA eT BT tT).2.1 (fA eT BT tT).2.2.1 (fA eT BT tT).2.2.2) (Env.cons x r)))).length <= WF (Mz Z))
    (hres : forall x, List.Mem x (den Gt r) ->
      (cV (vc (.list (.list (.list .nat)))
        (den (frontAt (fA eT BT tT).1 (fA eT BT tT).2.1 (fA eT BT tT).2.2.1 (fA eT BT tT).2.2.2) (Env.cons x r)))).length <= WF (Mz Z))
    (hc : (cV (vc (.list vTy) (LibAccFqRounds.mapL (fun x => den (frontAt (fA eT BT tT).1 (fA eT BT tT).2.1
      (fA eT BT tT).2.2.1 (fA eT BT tT).2.2.2) (Env.cons x r)) (den Gt r)))).length <= WF (Mz Z)) :
    VB (WF (Mz Z)) (Found.Pnp3348.vecsQT Gt eT BT tT) r := by
  have hGc : (cV (vc (.list glTy) (den Gt r))).length <= WF (Mz Z) := Found.Pnp3001.vb_res _ Gt r hl
  refine Found.Pnp3653.vb_vecsQ Gt eT BT tT r _ hl hn (fun x hx => ?_) (fun x hx => ?_) hres hc
  · exact Found.Pnp3659.vb_tupT _ _ _ _ _ _
      (vb_idx _ x r (Nat.le_trans (Found.Pnp3155.code_mem glTy hx) hGc))
      (vb_wk _ eT r x he) (vb_wk _ BT r x hB) (vb_wk _ tT r x ht) (htc x hx)
  · have hQ := Found.Pnp3657.vb_frontQ x.2.1 e0 B0 t0 X N Z (hp x hx) (hX x hx).1 h2 h4 h5
      (hX x hx).2 hN2 (hZ x hx) h14 h8 (hEK x hx) (hK x hx)
    have e1 : envQ x.2.1 e0 B0 t0 =
        envQ (den (fA eT BT tT).1 (Env.cons x r)) (den (fA eT BT tT).2.1 (Env.cons x r))
          (den (fA eT BT tT).2.2.1 (Env.cons x r)) (den (fA eT BT tT).2.2.2 (Env.cons x r)) := by
      show envQ x.2.1 e0 B0 t0 =
        envQ x.2.1 (den (ren eT (wk1 glTy)) (Env.cons x r)) (den (ren BT (wk1 glTy)) (Env.cons x r)) (den (ren tT (wk1 glTy)) (Env.cons x r))
      rw [den_wk1, den_wk1, den_wk1, he0, hB0, ht0]
    rw [e1, <- Found.Pnp3658.envR_eq] at hQ
    exact hQ

end Found.Pnp3660

#print axioms Found.Pnp3660.vb_idx
#print axioms Found.Pnp3660.vb_wk
#print axioms Found.Pnp3660.vb_vecsQP
