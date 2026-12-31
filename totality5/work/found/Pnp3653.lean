/-
  T330 piece 3653. found/Pnp3653 -- chain 3, step c5d-15g: the value bound of the seed count with the seed table
  computed by the front program.
  The seed vectors vecsQT Gt e B t (Pnp3348) map frontAt over the layer list, reading each layer's prime; with
  vb_frontAt (Pnp3652) at each entry and vb_mapGT (Pnp3154) the vector list has value bound W (vb_vecsQ). The seed
  product is prodT of it (vb_prodT of Pnp3498), and the seed count is its length (vb_len of Pnp3003), so the seed count
  of window 4's SYM function computed by the front program has value bound W under per-layer bounds on the tuple and on
  the front term and code bounds on the vectors, the products and the length (vb_ffSQ).
    * fA, vb_vecsQ, vb_ffSQ.
  Lean 4 core only, proofs by hand, no axioms.
-/
import found.Pnp3652
import found.Pnp3348
import found.Pnp3498
import found.Pnp3003

namespace Found.Pnp3653
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp2987 (ren wk1)
open Found.Pnp3001 (VB)
open Found.Pnp3240 (frontT)
open Found.Pnp3306 (glTy)
open Found.Pnp3310 (vTy)
open Found.Pnp3311 (tTy prodT)
open Found.Pnp3347 (tupT frontAt envR)
open Found.Pnp3479 (Suf)

variable {G : List Ty}

/-- the four arguments of frontAt at a layer. -/
def fA (eT BT tT : Tm G .nat) : Tm (glTy :: G) .nat × Tm (glTy :: G) .nat × Tm (glTy :: G) .nat × Tm (glTy :: G) .nat :=
  (.fst (.snd (.var .z)), ren eT (wk1 glTy), ren BT (wk1 glTy), ren tT (wk1 glTy))

/-- **the seed vectors computed by the front program have value bound W.** -/
theorem vb_vecsQ (Gt : Tm G (.list glTy)) (eT BT tT : Tm G .nat) (r : Env G) (W : Nat) (hl : VB W Gt r)
    (hn : (cV (vc (.list vTy) ([] : Ty.D (.list vTy)))).length <= W)
    (htv : forall x, List.Mem x (den Gt r) ->
      VB W (tupT (fA eT BT tT).1 (fA eT BT tT).2.1 (fA eT BT tT).2.2.1 (fA eT BT tT).2.2.2) (Env.cons x r))
    (hF : forall x, List.Mem x (den Gt r) ->
      VB W frontT (envR (fA eT BT tT).1 (fA eT BT tT).2.1 (fA eT BT tT).2.2.1 (fA eT BT tT).2.2.2 (Env.cons x r)))
    (hres : forall x, List.Mem x (den Gt r) ->
      (cV (vc (.list (.list (.list .nat)))
        (den (frontAt (fA eT BT tT).1 (fA eT BT tT).2.1 (fA eT BT tT).2.2.1 (fA eT BT tT).2.2.2) (Env.cons x r)))).length <= W)
    (hc : (cV (vc (.list vTy) (LibAccFqRounds.mapL (fun x => den (frontAt (fA eT BT tT).1 (fA eT BT tT).2.1
      (fA eT BT tT).2.2.1 (fA eT BT tT).2.2.2) (Env.cons x r)) (den Gt r)))).length <= W) :
    VB W (Found.Pnp3348.vecsQT Gt eT BT tT) r :=
  Found.Pnp3154.vb_mapGT (l := Gt) (hl := hl) (hn := hn)
    (hf := fun x hx => Found.Pnp3652.vb_frontAt _ _ _ _ (Env.cons x r) W (htv x hx) (hF x hx) (hres x hx)) (hc := hc)

/-- **the seed count computed by the front program has value bound W.** -/
theorem vb_ffSQ (Gt : Tm G (.list glTy)) (eT BT tT : Tm G .nat) (r : Env G) (W : Nat)
    (hV : VB W (Found.Pnp3348.vecsQT Gt eT BT tT) r)
    (hP : forall l, Suf l (den (Found.Pnp3348.vecsQT Gt eT BT tT) r) ->
      (cV (vc (.list (.list tTy)) (LibAccProdBad.prodL' l))).length <= W)
    (hlen : 6 * (den (prodT (Found.Pnp3348.vecsQT Gt eT BT tT)) r).length + 2 <= W) :
    VB W (Found.Pnp2989.lenT (prodT (Found.Pnp3348.vecsQT Gt eT BT tT))) r :=
  Found.Pnp3003.vb_len W _ r (Found.Pnp3498.vb_prodT W _ r hV hP) hlen

end Found.Pnp3653

#print axioms Found.Pnp3653.vb_vecsQ
#print axioms Found.Pnp3653.vb_ffSQ
