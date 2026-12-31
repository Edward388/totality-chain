/-
  T330 piece 3499. found/Pnp3499 -- chain 3, step c5d-12b: the value bound of the vector term vecsT.
  vecsT ST Gt (Pnp3310) maps each layer entry x of Gt to the vector nthG [] ST x.2.1. Inside the map the layer entry,
  its tail x.2 and its number x.2.1 are parts of an entry of Gt, so they code no longer than Gt; the table ST is the
  outer one seen through the weakening; the default [] codes as the empty list. So vecsT stays below W when ST and Gt
  do and its result codes at most W (vb_vecsT).
    * vb_vecsT.
  CIC dependence: none.
-/
import found.Pnp3310
import found.Pnp3155
import found.Pnp3409
namespace Found.Pnp3499
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp2965 (cV)
open Found.Pnp3001 (VB vb_res)
open Found.Pnp3011 (vb_ren)
open Found.Pnp2987 (wk1 agree_wk1)
open Found.Pnp3150 (mapGT den_mapGT)
open Found.Pnp3154 (vb_mapGT)
open Found.Pnp3155 (code_nil_le code_mem)
open Found.Pnp3306 (glTy)
open Found.Pnp3310 (vTy vecsT)
open Found.Pnp3409 (vb_nthGT)

variable {G : List Ty}

/-- **the value bound of the vector term.** -/
theorem vb_vecsT (W : Nat) (ST : Tm G (.list vTy)) (Gt : Tm G (.list glTy)) (r : Env G) (hS : VB W ST r) (hG : VB W Gt r)
    (hc : (cV (vc (.list vTy) (den (vecsT ST Gt) r))).length <= W) : VB W (vecsT ST Gt) r := by
  have hc' := Nat.le_trans (Nat.le_of_eq (congrArg (fun l => (cV (vc (.list vTy) l)).length) (den_mapGT _ _ _).symm)) hc
  have hn : (cV (vc (.list vTy) ([] : List (Ty.D vTy)))).length <= W := Nat.le_trans (code_nil_le _ _) hc'
  refine vb_mapGT W _ r Gt hG hn (fun x hx => ?_) hc'
  have hx' : (cV (vc glTy x)).length <= W := Nat.le_trans (code_mem _ hx) (vb_res W Gt r hG)
  have h2 : (cV (vc (.prod .nat (.prod .nat .nat)) x.2)).length <= W :=
    Nat.le_trans (Found.Pnp242.len_enc (cV (vc _ x.1)) (cV (vc _ x.2))) hx'
  have h21 : (cV (vc .nat x.2.1)).length <= W :=
    Nat.le_trans (Found.Pnp3131.le_enc (cV (vc _ x.2.1)) (cV (vc _ x.2.2))) h2
  exact vb_nthGT W .nil (Found.Pnp2987.ren ST (wk1 glTy)) (.fst (.snd (.var .z))) (Env.cons x r) hn
    (vb_ren W ST (wk1 glTy) r _ (agree_wk1 glTy r x) hS) ⟨h21, h2, hx'⟩

end Found.Pnp3499

#print axioms Found.Pnp3499.vb_vecsT
