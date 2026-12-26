/-
  T330 piece 2966. found/Pnp2966 -- cell 3, step C3-7 (s3, VL4a): the code step of the language VL is computed by
  a register program on every string.
  The total readers fET and sET of Pnp261 and Pnp2181 equal fE and sE everywhere, so every branch of the code step
  (also the branches a selection throws away) is computed on every string. Small combinators (cfE, csE, cEnc, cLen,
  cSel, cKc) build the layers: the body lookup nthS, the selection chain selL over a list of computed functions, the
  frame layers evQ, mkP, ahP, atP, brP, clP, frP and the whole step (cf_stepC).
    * T, cfE, csE, cF, cS2, cEnc, cLen, cSel, cKc, c_evK, c_brK, c_clK, c_hd, c_tl, c_nth, AllC, c_selL, c_evQ, c_mkP,
      c_ahP, c_atP, c_brP, c_clP, c_frP, cf_stepC.
  CIC dependence: none.
-/
import found.Pnp2965
import found.Pnp2181
import found.Pnp1010
import found.Pnp1023
namespace Found.Pnp2966
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf219 (CompF fE sE cf_comp cf_ext cf_id)
open Found.Pnp241 (selE)
open Found.Pnp2963
open Found.Pnp2964
open Found.Pnp2965

abbrev T : List Bool -> Prop := fun _ => True

theorem cfE : CompF T fE := cf_ext T Found.Pnp261.fET fE Found.Pnp261.cf_fET (fun z _ => (Found.Pnp261.fET_val z).symm)
theorem csE : CompF T sE := cf_ext T Found.Pnp2181.sET sE Found.Pnp2181.cf_sET (fun z _ => (Found.Pnp2181.sET_val z).symm)

theorem cF (X : List Bool -> List Bool) (cX : CompF T X) : CompF T (fun z => fE (X z)) :=
  cf_comp T T X fE cX cfE (fun _ _ => True.intro)
theorem cS2 (X : List Bool -> List Bool) (cX : CompF T X) : CompF T (fun z => sE (X z)) :=
  cf_comp T T X sE cX csE (fun _ _ => True.intro)
theorem cEnc (X Y : List Bool -> List Bool) (cX : CompF T X) (cY : CompF T Y) : CompF T (fun z => enc (X z) (Y z)) :=
  Found.Owf274.cf_cons2 T X Y cX cY
theorem cLen (X : List Bool -> List Bool) (cX : CompF T X) : CompF T (fun z => tr (X z).length) :=
  Found.Pnp1023.cf_lenOf T X cX
theorem cSel (X Y : List Bool -> List Bool) (x k : List Bool -> Nat) (cX : CompF T X) (cY : CompF T Y)
    (cx : CompF T (fun z => tr (x z))) (ck : CompF T (fun z => tr (k z))) : CompF T (fun z => selE (X z) (Y z) (x z) (k z)) :=
  Found.Pnp1010.cf_sel T X Y x k cX cY cx ck
theorem cKc (l : List Bool) : CompF T (fun _ => l) := Found.Pnp271.cf_const T l

/-- a selection on whether the first part of a computed code is empty. -/
theorem cSel0 (X Y W : List Bool -> List Bool) (cX : CompF T X) (cY : CompF T Y) (cW : CompF T W) :
    CompF T (fun z => selE (X z) (Y z) (fE (W z)).length 0) :=
  cSel X Y (fun z => (fE (W z)).length) (fun _ => 0) cX cY (cLen _ (cF W cW)) (cKc [])

theorem c_evK (a b : List Bool -> List Bool) (ca : CompF T a) (cb : CompF T b) : CompF T (fun z => evK (a z) (b z)) :=
  cEnc _ _ (cKc (tr 0)) (cEnc a b ca cb)
theorem c_brK (a b c : List Bool -> List Bool) (ca : CompF T a) (cb : CompF T b) (cc : CompF T c) :
    CompF T (fun z => brK (a z) (b z) (c z)) :=
  cEnc _ _ (cKc (tr 4)) (cEnc _ _ ca (cEnc b c cb cc))
theorem c_clK (a : List Bool -> List Bool) (ca : CompF T a) : CompF T (fun z => clK (a z)) :=
  cEnc _ _ (cKc (tr 5)) ca

theorem c_hd (X : List Bool -> List Bool) (cX : CompF T X) : CompF T (fun z => hdC (X z)) :=
  cSel0 (fun _ => NIL) (fun z => fE (X z)) X (cKc NIL) (cF X cX) cX
theorem c_tl (X : List Bool -> List Bool) (cX : CompF T X) : CompF T (fun z => tlC (X z)) :=
  cSel0 (fun _ => NIL) (fun z => sE (X z)) X (cKc NIL) (cS2 X cX) cX

theorem c_nth (x : List Bool -> Nat) (cx : CompF T (fun z => tr (x z))) :
    forall (P : List E) (j : Nat), CompF T (fun z => nthS P j (x z))
  | [], _ => cKc (cE .nl)
  | e :: P, j => cSel (fun _ => cE e) (fun z => nthS P (j + 1) (x z)) x (fun _ => j) (cKc (cE e)) (c_nth x cx P (j + 1))
      cx (cKc (tr j))

def AllC : List (List Bool -> List Bool) -> Prop
  | [] => True
  | f :: fs => CompF T f /\ AllC fs

theorem c_selL (t : List Bool -> Nat) (ct : CompF T (fun z => tr (t z))) :
    forall (fs : List (List Bool -> List Bool)) (j : Nat), AllC fs -> CompF T (fun z => selL (fs.map (fun f => f z)) j (t z))
  | [], _, _ => cKc []
  | f :: fs, j, h => cSel f (fun z => selL (fs.map (fun f => f z)) (j + 1) (t z)) t (fun _ => j) h.1
      (c_selL t ct fs (j + 1) h.2) ct (cKc (tr j))

section
variable (p r v w : List Bool -> List Bool) (cp : CompF T p) (cr : CompF T r) (cv : CompF T v) (cw : CompF T w)
include cp cr cv

theorem c_evQ : CompF T (fun z => evQ (p z) (r z) (v z)) := by
  have cep : CompF T (fun z => sE (fE (p z))) := cS2 _ (cF p cp)
  have cxc : CompF T (fun z => sE (p z)) := cS2 p cp
  have g0 : CompF T (fun z => enc (r z) (enc (sE (p z)) (v z))) := cEnc _ _ cr (cEnc _ _ cxc cv)
  have g1 : CompF T (fun z => enc (r z) (enc NIL (v z))) := cEnc _ _ cr (cEnc _ _ (cKc NIL) cv)
  have g2 : CompF T (fun z => enc (enc (evK (fE (sE (fE (p z)))) (sE (p z))) (enc (evK (sE (sE (fE (p z)))) (sE (p z)))
      (enc mkK (r z)))) (v z)) :=
    cEnc _ _ (cEnc _ _ (c_evK _ _ (cF _ cep) cxc) (cEnc _ _ (c_evK _ _ (cS2 _ cep) cxc) (cEnc _ _ (cKc mkK) cr))) cv
  have g3 : CompF T (fun z => enc (enc (evK (sE (fE (p z))) (sE (p z))) (enc ahK (r z))) (v z)) :=
    cEnc _ _ (cEnc _ _ (c_evK _ _ cep cxc) (cEnc _ _ (cKc ahK) cr)) cv
  have g4 : CompF T (fun z => enc (enc (evK (sE (fE (p z))) (sE (p z))) (enc atK (r z))) (v z)) :=
    cEnc _ _ (cEnc _ _ (c_evK _ _ cep cxc) (cEnc _ _ (cKc atK) cr)) cv
  have g5 : CompF T (fun z => enc (enc (evK (fE (sE (fE (p z)))) (sE (p z)))
      (enc (brK (fE (sE (sE (fE (p z))))) (sE (sE (sE (fE (p z))))) (sE (p z))) (r z))) (v z)) :=
    cEnc _ _ (cEnc _ _ (c_evK _ _ (cF _ cep) cxc)
      (cEnc _ _ (c_brK _ _ _ (cF _ (cS2 _ cep)) (cS2 _ (cS2 _ cep)) cxc) cr)) cv
  have g6 : CompF T (fun z => enc (enc (evK (sE (sE (fE (p z)))) (sE (p z))) (enc (clK (fE (sE (fE (p z))))) (r z))) (v z)) :=
    cEnc _ _ (cEnc _ _ (c_evK _ _ (cS2 _ cep) cxc) (cEnc _ _ (c_clK _ (cF _ cep)) cr)) cv
  exact cf_ext T _ _ (c_selL (fun z => (fE (fE (p z))).length) (cLen _ (cF _ (cF p cp))) [_, _, _, _, _, _, _] 0
    ⟨g0, g1, g2, g3, g4, g5, g6, True.intro⟩) (fun _ _ => rfl)

omit cp in
include cw in
theorem c_mkP : CompF T (fun z => mkP (r z) (v z) (w z)) :=
  cf_ext T _ _ (cSel0 w _ v cw (cSel0 w _ (fun z => sE (v z)) cw
    (cEnc _ _ cr (cEnc _ _ (cEnc _ _ (cF _ (cS2 v cv)) (cF v cv)) (cS2 _ (cS2 v cv)))) (cS2 v cv)) cv) (fun _ _ => rfl)

omit cp in
include cw in
theorem c_ahP : CompF T (fun z => ahP (r z) (v z) (w z)) :=
  cf_ext T _ _ (cSel0 w _ v cw (cEnc _ _ cr (cEnc _ _ (c_hd _ (cF v cv)) (cS2 v cv))) cv) (fun _ _ => rfl)

omit cp in
include cw in
theorem c_atP : CompF T (fun z => atP (r z) (v z) (w z)) :=
  cf_ext T _ _ (cSel0 w _ v cw (cEnc _ _ cr (cEnc _ _ (c_tl _ (cF v cv)) (cS2 v cv))) cv) (fun _ _ => rfl)

include cw in
theorem c_brP : CompF T (fun z => brP (p z) (r z) (v z) (w z)) :=
  cf_ext T _ _ (cSel0 w _ v cw (cSel0 _ _ (fun z => fE (v z))
    (cEnc _ _ (cEnc _ _ (c_evK _ _ (cF p cp) (cS2 _ (cS2 p cp))) cr) (cS2 v cv))
    (cEnc _ _ (cEnc _ _ (c_evK _ _ (cF _ (cS2 p cp)) (cS2 _ (cS2 p cp))) cr) (cS2 v cv)) (cF v cv)) cv) (fun _ _ => rfl)

include cw in
theorem c_clP (P : List E) : CompF T (fun z => clP P (p z) (r z) (v z) (w z)) :=
  cf_ext T _ _ (cSel0 w _ v cw (cEnc _ _ (cEnc _ _ (c_evK _ _ (c_nth (fun z => (p z).length) (cLen p cp) P 0) (cF v cv)) cr)
    (cS2 v cv)) cv) (fun _ _ => rfl)

end

theorem c_frP (P : List E) (k r v w : List Bool -> List Bool) (ck : CompF T k) (cr : CompF T r) (cv : CompF T v)
    (cw : CompF T w) : CompF T (fun z => frP P (k z) (r z) (v z) (w z)) := by
  have cp : CompF T (fun z => sE (k z)) := cS2 k ck
  exact cf_ext T _ _ (c_selL (fun z => (fE (k z)).length) (cLen _ (cF k ck)) [_, _, _, _, _, _] 0
    ⟨c_evQ _ r v cp cr cv, c_mkP r v w cr cv cw, c_ahP r v w cr cv cw, c_atP r v w cr cv cw, c_brP _ r v w cp cr cv cw,
      c_clP _ r v w cp cr cv cw P, True.intro⟩) (fun _ _ => rfl)

/-- **The code step of VL is computed on every string.** -/
theorem cf_stepC (P : List E) : CompF T (stepC P) :=
  cf_ext T _ _ (cSel0 (fun z => z) _ (fun z => fE z) (cf_id T)
    (c_frP P _ _ _ (fun z => z) (cF _ cfE) (cS2 _ cfE) csE (cf_id T)) cfE) (fun _ _ => rfl)

end Found.Pnp2966

#print axioms Found.Pnp2966.cfE
#print axioms Found.Pnp2966.csE
#print axioms Found.Pnp2966.cF
#print axioms Found.Pnp2966.cS2
#print axioms Found.Pnp2966.cEnc
#print axioms Found.Pnp2966.cLen
#print axioms Found.Pnp2966.cSel
#print axioms Found.Pnp2966.cKc
#print axioms Found.Pnp2966.cSel0
#print axioms Found.Pnp2966.c_evK
#print axioms Found.Pnp2966.c_brK
#print axioms Found.Pnp2966.c_clK
#print axioms Found.Pnp2966.c_hd
#print axioms Found.Pnp2966.c_tl
#print axioms Found.Pnp2966.c_nth
#print axioms Found.Pnp2966.c_selL
#print axioms Found.Pnp2966.c_evQ
#print axioms Found.Pnp2966.c_mkP
#print axioms Found.Pnp2966.c_ahP
#print axioms Found.Pnp2966.c_atP
#print axioms Found.Pnp2966.c_brP
#print axioms Found.Pnp2966.c_clP
#print axioms Found.Pnp2966.c_frP
#print axioms Found.Pnp2966.cf_stepC
