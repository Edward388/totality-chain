/-
  T330 piece 3369. found/Pnp3369 -- chain 3, step 18t-11h-20j: the plain value of a bit-list term as one program.
  cf_of_VB (Pnp3047) gives the VL code cV (vc (list bool) v) of a term's value. The front program must put the plain bit
  lists into the decider's registers. Pairing the code with an empty context (cf_pair, cf_const) gives an RM input of the
  list map (the code is cList of the element codes, cV_vcL), and the bit decoder of Pnp3133 turns it back into the plain
  list (cf_decB, decB_val). So under the hypotheses of cf_of_VB the plain value is one program (cf_bitsT).
    * cf_bitsT.
  CIC dependence: none.
-/
import found.Pnp3047
import found.Pnp3133
namespace Found.Pnp3369
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp4 (enc)
open Found.Pnp2965 (cV)
open Found.Pnp3 (PE pe)
open Found.Owf219 (CompF cf_comp cf_ext cf_pair)

/-- **the plain value of a bit-list term is one program.** -/
theorem cf_bitsT {G : List Ty} (tm : Tm G (.list .bool)) (R : List Bool -> Prop) (X : List Bool -> List Bool)
    (rho : List Bool -> Env G) (QW QE : PE) (cX : CompF R X) (hX : forall z, R z -> X z = cV (envCode (rho z)))
    (hV : forall z, R z -> Found.Pnp3001.VB (pe QW z.length) tm (rho z))
    (hE : forall z, R z -> (cV (envCode (rho z))).length <= pe QE z.length) :
    CompF R (fun z => den tm (rho z)) := by
  have c1 := Found.Pnp3047.cf_of_VB tm R X rho QW QE cX hX hV hE
  have c2 : CompF R (fun z => enc [] (enc (cV (vc (.list .bool) (den tm (rho z)))) [])) :=
    cf_pair R (fun _ => []) _ (Found.Pnp271.cf_const R []) c1
  have c3 := cf_comp R (Found.Pnp1001.RM (fun _ => True) (fun _ => True) Found.Pnp3133.bitE (.c 1)) _
    (Found.Pnp1001.mapR Found.Pnp3133.bitE []) c2 (Found.Pnp3133.cf_decB (fun _ => True)) (fun z _ => by
      show Found.Pnp1001.RM (fun _ => True) (fun _ => True) Found.Pnp3133.bitE (.c 1)
        (enc [] (enc (cV (vc (.list .bool) (den tm (rho z)))) []))
      rw [show cV (vc (.list .bool) (den tm (rho z))) = Found.Pnp614.cList (fun y => y)
        (Found.Pnp3133.lcF (vc .bool) (den tm (rho z))) from Found.Pnp3133.cV_vcL (vc .bool) _]
      exact Found.Pnp3133.rm_decB _ [] _ True.intro)
  exact cf_ext R _ _ c3 (fun z _ => (Found.Pnp3133.decB_val [] (den tm (rho z))).symm)

end Found.Pnp3369

#print axioms Found.Pnp3369.cf_bitsT
