/-
  T330 piece 3409. found/Pnp3409 -- chain 3, step 18t-11h-20x(b4a): the value bound of list indexing.
  Iterating a map that never makes codes longer never makes codes longer (nrec_le). The tail steps of the indexing term
  nthGT d a i are such a map, so every intermediate suffix of a has code at most the code of a, and when d, a and i
  have value bound W so does nthGT d a i (vb_nthGT).
    * nrec_le, vb_nthGT.
  CIC dependence: none.
-/
import found.Pnp3165
import found.Pnp3310
namespace Found.Pnp3409
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp2989 (hdT tlT)
open Found.Pnp3001 (VB vb_res)
open Found.Pnp3310 (nthGT)

theorem nrec_le {A : Type} (c : A -> Nat) (z : A) (f : Nat -> A -> A) (hf : forall i y, c (f i y) <= c y) :
    forall j : Nat, c (nrec z f j) <= c z
  | 0 => Nat.le_refl _
  | j + 1 => Nat.le_trans (hf j (nrec z f j)) (nrec_le c z f hf j)

variable {G : List Ty}

/-- **the value bound of list indexing.** -/
theorem vb_nthGT {t : Ty} (W : Nat) (d : Tm G t) (a : Tm G (.list t)) (i : Tm G .nat) (r : Env G)
    (hd : VB W d r) (ha : VB W a r) (hi : VB W i r) : VB W (nthGT d a i) r := by
  have hA := vb_res W a r ha
  have hstep : forall j (y : Ty.D (.list t)),
      (cV (vc (.list t) (den (G := .list t :: .nat :: G) (tlT (.var .z)) (Env.cons y (Env.cons (t := .nat) j r))))).length <=
        (cV (vc (.list t) y)).length := fun j y => Found.Pnp3165.lc_tl t y
  have hN := nrec_le (fun y : Ty.D (.list t) => (cV (vc (.list t) y)).length) (den a r)
    (fun j y => den (G := .list t :: .nat :: G) (tlT (.var .z)) (Env.cons y (Env.cons (t := .nat) j r))) hstep
  refine Found.Pnp3165.vb_hd W d _ r hd ⟨Nat.le_trans (hN (den i r)) hA, hi, ha, fun j _ => ?_⟩
  exact Found.Pnp3165.vb_tl W (.var .z) _ (Nat.le_trans (hN j) hA)

end Found.Pnp3409

#print axioms Found.Pnp3409.nrec_le
#print axioms Found.Pnp3409.vb_nthGT
