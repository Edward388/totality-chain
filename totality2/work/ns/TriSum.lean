/-
  ns/TriSum.lean — T37 (goal G859c2-s3k, piece d1): the explicit Galerkin enstrophy steps (ns/TriStep) summed in time
  with the mixed Young bound (ns/YoungCubic2), over an ordered ring. For a run u_t with
  (1 + hνw_r)u_{t+1,r} = u_{t,r} + hN_{t,r} on the modes l, with
      Z_t = Σ w|u_t|²,  A_t = Σ w²|u_t|²,  S_t = Σ w (u_{t+1}·N_t),
  and the per-step bound m·νS_t ≤ a·A_{t+1} + b·A_t + C·Z_t³ with D + a + b ≤ mν²:
      2h·D·Σ_{t<n} A_{t+1} ≤ mνZ_0 + 2h·b·A_0 + 2h·C·Σ_{t<n} Z_t³.
    Zf, Af, Sf, asum_tri
  Lean 4 core plus ns/TriStep, ns/YoungCubic2.
-/
import ns.TriStep
import ns.YoungCubic2

namespace TriSum
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge EnstGlobal AsumCubic AsumZb FourierGalerkin ForceBound EnstStep

section Ring
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}

/-- enstrophy Z_t = Σ w|u_t|² -/
def Zf (l : List I) (w : I → R) (u : Nat → I → V3 R) (t : Nat) : R := lsum K (fun r => K.mul (w r) (dot3 K (u t r) (u t r))) l
/-- palinstrophy A_t = Σ w²|u_t|² -/
def Af (l : List I) (w : I → R) (u : Nat → I → V3 R) (t : Nat) : R :=
  lsum K (fun r => K.mul (K.mul (w r) (w r)) (dot3 K (u t r) (u t r))) l
/-- the trilinear term S_t = Σ w (u_{t+1}·N_t) -/
def Sf (l : List I) (w : I → R) (u N : Nat → I → V3 R) (t : Nat) : R :=
  lsum K (fun r => K.mul (w r) (dot3 K (u (t + 1) r) (N t r))) l

/-- **The summed explicit enstrophy steps with the mixed bound.** -/
theorem asum_tri (l : List I) (h ν m a b C D : R) (hh : O.nn h) (hν : O.nn ν) (hm : O.nn m) (hb : O.nn b)
    (w : I → R) (hw : ∀ r, O.nn (w r)) (u N : Nat → I → V3 R)
    (hs : ∀ t r, Step K h ν (w r) (u (t + 1) r) (u t r) (N t r))
    (hmix : ∀ t, Le K O.toCone (K.mul m (K.mul ν (Sf K l w u N t)))
      (K.add (K.add (K.mul a (Af K l w u (t + 1))) (K.mul b (Af K l w u t)))
        (K.mul C (K.mul (Zf K l w u t) (K.mul (Zf K l w u t) (Zf K l w u t))))))
    (hD : Le K O.toCone (K.add D (K.add a b)) (K.mul m (K.mul ν ν))) (n : Nat) :
    Le K O.toCone (K.mul (K.add h h) (K.mul D (sumN K (fun t => Af K l w u (t + 1)) n)))
      (K.add (K.add (K.mul m (K.mul ν (Zf K l w u 0))) (K.mul (K.add h h) (K.mul b (Af K l w u 0))))
        (K.mul (K.add h h) (K.mul C (sumN K (fun t => K.mul (Zf K l w u t) (K.mul (Zf K l w u t) (Zf K l w u t))) n)))) := by
  have step : ∀ t, Le K O.toCone (Q K ν (K.add h h) (Zf K l w u) (Af K l w u) (t + 1))
      (K.add (K.mul ν (Zf K l w u t)) (K.mul (K.add h h) (K.mul ν (Sf K l w u N t)))) := by
    intro t
    have t1 : Le K O.toCone (Q K ν (K.add h h) (Zf K l w u) (Af K l w u) (t + 1))
        (K.add (K.mul ν (Zf K l w u t)) (K.mul (K.mul (K.add h h) ν) (Sf K l w u N t))) :=
      TriStep.tri_step K O.toCone l h ν hν w hw (u (t + 1)) (u t) (N t) (hs t)
    exact le_trans' K O.toCone _ _ _ t1 (le_of_eq3 K O _ _ (by lib_ring))
  have hZ : ∀ t, O.nn (Zf K l w u t) := fun t =>
    lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (hw r) (dot3_nn K O.toCone (u t r))) l
  have hA : ∀ t, O.nn (Af K l w u t) := fun t =>
    lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (O.nn_mul _ _ (hw r) (hw r)) (dot3_nn K O.toCone (u t r))) l
  exact YoungCubic2.asum_mixed K O ν (K.add h h) m a b C D (Zf K l w u) (Af K l w u) (fun t => K.mul ν (Sf K l w u N t))
    hν (O.nn_add _ _ hh hh) hm hb hZ hA step hmix hD n

end Ring

end TriSum

#print axioms TriSum.asum_tri
