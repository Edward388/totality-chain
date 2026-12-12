/-
  T330 piece 262. found/Pnp262 -- polynomial time is inside nondeterministic polynomial time for
  register machines, and NP_RM has no single polynomial bound (route V1, steps 2 and 3).

  A decider D within pe e steps is one stage of the staged programs (Owf125.frun) run with fuel
  pe e: after N <= pe e |x| steps it is at its end with register 16 fixed (Pnp85.run_stay). Its
  output function is therefore Comp, and so is its composite with the total pair reader
  Pnp261.fET. A verifier that reads the first part of enc x w and runs D on it puts every
  language of P_RM into NP_RM (with the empty witness). With Pnp260 this gives, for every
  polynomial A, a language of NP_RM that no register program decides within pe A steps.
    * optD, outF, res_dec, comp_outF, inP_of_comp;
    * p_sub_np, np_no_fixed_bound.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp261
import found.Pnp260

namespace Found.Pnp262

open Found.Pnp3 (PE pe)
open Found.Pnp20 (Ins Cfg run beq_refl')
open Found.Pnp4 (enc)
open Found.Pnp59 (inpR)
open Found.Owf4 (DecRM InPrm InNPrm resRM outBit)
open Found.Owf125 (frun)
open Found.Owf185 (Comp comp_comp)
open Found.Pnp260 (comp_of_cfT dec_of_comp Ldg rm_hierarchy)
open Found.Pnp261 (fET fET_enc cf_fET)

def optD : Option (List Bool) -> List Bool
  | none => []
  | some y => y

def outF (D : List Ins) (e : PE) (x : List Bool) : List Bool := optD (resRM D (pe e x.length) x)

theorem res_dec (D : List Ins) (e : PE) (L : List Bool -> Bool) (hD : DecRM D e L) (x : List Bool) :
    resRM D (pe e x.length) x = some (outF D e x) /\ outBit (outF D e x) = L x := by
  have ⟨N, y, hN, hr, _, hout⟩ := hD x
  have hs := Found.Pnp85.run_stay D N (pe e x.length) hN _ y hr
  have hres : resRM D (pe e x.length) x = some (y 16) := by
    show Found.Owf4.selOL (Nat.beq (run D (pe e x.length) (Cfg.mk 0 (inpR x))).pc D.length)
      (some ((run D (pe e x.length) (Cfg.mk 0 (inpR x))).regs 16)) none = _
    rw [hs.1, beq_refl', hs.2 16]
    rfl
  have ho : outF D e x = y 16 := by
    show optD (resRM D (pe e x.length) x) = _
    rw [hres]
    rfl
  rw [ho]
  exact And.intro hres hout

theorem comp_outF (D : List Ins) (e : PE) (L : List Bool -> Bool) (hD : DecRM D e L) : Comp (outF D e) :=
  Exists.intro [D] (Exists.intro e (fun x => by
    show Found.Owf124.pick (resRM D (pe e x.length) x) (frun [] (pe e x.length)) none = _
    rw [(res_dec D e L hD x).1]
    rfl))

theorem inP_of_comp (f : List Bool -> List Bool) (h : Comp f) : InPrm (fun x => outBit (f x)) :=
  match Found.Owf446.comp_rm' f h with
  | Exists.intro F (Exists.intro e hF) => Exists.intro F (Exists.intro e (dec_of_comp F e f hF))

theorem p_sub_np (L : List Bool -> Bool) (hL : InPrm L) : InNPrm L := by
  have ⟨D, e, hD⟩ := hL
  have hc : Comp (fun z => outF D e (fET z)) := comp_comp fET (outF D e) (comp_of_cfT fET cf_fET) (comp_outF D e L hD)
  refine Exists.intro (fun z => outBit (outF D e (fET z))) (Exists.intro (.c 0)
    (And.intro (inP_of_comp _ hc) (fun x => Iff.intro (fun h => ?_) (fun h => ?_))))
  · refine Exists.intro [] (And.intro (Nat.zero_le _) ?_)
    show outBit (outF D e (fET (enc x []))) = true
    rw [fET_enc, (res_dec D e L hD x).2]
    exact h
  · have ⟨w, _, hw⟩ := h
    have e1 : outBit (outF D e (fET (enc x w))) = L x := by rw [fET_enc, (res_dec D e L hD x).2]
    exact e1.symm.trans hw

theorem np_no_fixed_bound (A : PE) :
    Exists fun L : List Bool -> Bool => InNPrm L /\ forall D e, (forall n, pe e n <= pe A n) -> DecRM D e L -> False :=
  Exists.intro (Ldg A) (And.intro (p_sub_np (Ldg A) (rm_hierarchy A).1) (rm_hierarchy A).2)

end Found.Pnp262

#print axioms Found.Pnp262.res_dec
#print axioms Found.Pnp262.comp_outF
#print axioms Found.Pnp262.inP_of_comp
#print axioms Found.Pnp262.p_sub_np
#print axioms Found.Pnp262.np_no_fixed_bound
