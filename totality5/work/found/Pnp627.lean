/-
  T330 piece 627. found/Pnp627 -- adding 2^j to a binary number is computed (route W, algorithmic
  side: Pnp611.addP, the accumulator step at a leaf of the search).

  addP j x is x padded with zeros to length j (x ++ dp |x| (zs j)), its first j bits, then inc of
  the rest (addP_eq). On inputs enc (1^j) (enc x []) this is assembled from Pnp625.zsF,
  Pnp626.incF and the take, drop and append maps (cf_addF), with value addP j x (addF_val).
    * PA, padF, addF;
    * addP_eq, pa_e, pa_e2, cf_addF, addF_val.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp626

namespace Found.Pnp627

open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf37 (tk dp)
open Found.Owf147 (tr_len)
open Found.Owf219 (CompF cf_comp cf_ext cf_mono IsE IsE2 fE sE cf_fst fE_enc sE_enc)
open Found.Owf221 (cf_snd)
open Found.Owf222 (cf_len)
open Found.Owf274 (cf_app2)
open Found.Owf275 (cf_tk2 cf_dp2)
open Found.Pnp611 (inc addP)
open Found.Pnp615 (dp0)
open Found.Pnp620 (dpn)
open Found.Pnp625 (zs zsF cf_zsF zsF_val)
open Found.Pnp626 (incF cf_incF incF_val)

theorem addP_eq : forall (j : Nat) (x : List Bool),
    addP j x = tk j (x ++ dp x.length (zs j)) ++ inc (dp j (x ++ dp x.length (zs j)))
  | 0, x => by
    show inc x = tk 0 (x ++ dp x.length []) ++ inc (dp 0 (x ++ dp x.length []))
    rw [dpn, Found.Owf125.app_nil', Found.Owf282.tk0, dp0]
    try rfl
  | j + 1, [] => by
    have e := addP_eq j []
    have e2 : ([] : List Bool) ++ dp ([] : List Bool).length (zs j) = zs j := dp0 (zs j)
    rw [e2] at e
    show false :: addP j [] = false :: (tk j (zs j) ++ inc (dp j (zs j)))
    rw [e]
  | j + 1, b :: bs => by
    show b :: addP j bs = b :: (tk j (bs ++ dp bs.length (zs j)) ++ inc (dp j (bs ++ dp bs.length (zs j))))
    rw [addP_eq j bs]

def PA (z : List Bool) : Prop := Exists fun j => Exists fun x => z = enc (tr j) (enc x [])

def padF (z : List Bool) : List Bool := fE (sE z) ++ dp (fE (sE z)).length (zsF (fE z))

def addF (z : List Bool) : List Bool := tk (fE z).length (padF z) ++ incF (dp (fE z).length (padF z))

theorem pa_e (z : List Bool) (h : PA z) : IsE z := by
  have ⟨j, x, hz⟩ := h
  exact ⟨tr j, _, hz⟩

theorem pa_e2 (z : List Bool) (h : PA z) : IsE2 z := by
  have ⟨j, x, hz⟩ := h
  exact ⟨tr j, x, [], hz⟩

theorem cf_addF : CompF PA addF := by
  have cJ : CompF PA fE := cf_mono IsE PA fE cf_fst pa_e
  have cX : CompF PA (fun z => fE (sE z)) := cf_mono IsE2 PA _ cf_snd pa_e2
  have cZ : CompF PA (fun z => zsF (fE z)) := cf_comp PA (fun _ => True) fE zsF cJ cf_zsF (fun _ _ => True.intro)
  have cXL : CompF PA (fun z => tr (fE (sE z)).length) :=
    cf_comp PA (fun _ => True) _ (fun y => tr y.length) cX (cf_len _) (fun _ _ => True.intro)
  have cP : CompF PA padF :=
    cf_app2 PA _ _ cX (cf_dp2 PA _ _ cXL cZ (fun z => (fE (sE z)).length) (fun _ _ => rfl))
  have hk : forall z, PA z -> fE z = tr (fE z).length := fun z h => by
    have ⟨j, x, hz⟩ := h
    rw [hz, fE_enc, tr_len]
  have cT : CompF PA (fun z => tk (fE z).length (padF z)) := cf_tk2 PA fE padF cJ cP (fun z => (fE z).length) hk
  have cD : CompF PA (fun z => dp (fE z).length (padF z)) := cf_dp2 PA fE padF cJ cP (fun z => (fE z).length) hk
  have cI : CompF PA (fun z => incF (dp (fE z).length (padF z))) :=
    cf_comp PA (fun _ => True) _ incF cD cf_incF (fun _ _ => True.intro)
  exact cf_app2 PA _ _ cT cI

/-- The value: addP j x. -/
theorem addF_val (j : Nat) (x : List Bool) : addF (enc (tr j) (enc x [])) = addP j x := by
  show tk (fE (enc (tr j) (enc x []))).length (fE (sE (enc (tr j) (enc x []))) ++
      dp (fE (sE (enc (tr j) (enc x [])))).length (zsF (fE (enc (tr j) (enc x []))))) ++
    incF (dp (fE (enc (tr j) (enc x []))).length (fE (sE (enc (tr j) (enc x []))) ++
      dp (fE (sE (enc (tr j) (enc x [])))).length (zsF (fE (enc (tr j) (enc x [])))))) = _
  rw [sE_enc, fE_enc, fE_enc, zsF_val, tr_len, incF_val, addP_eq]

end Found.Pnp627

#print axioms Found.Pnp627.addP_eq
#print axioms Found.Pnp627.pa_e
#print axioms Found.Pnp627.pa_e2
#print axioms Found.Pnp627.cf_addF
#print axioms Found.Pnp627.addF_val
