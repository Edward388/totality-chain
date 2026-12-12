/-
  T330 piece 971. found/Pnp971 -- circuit value is in P_RM (route (a)-3, CVP in P_RM, step 16: the
  map z |-> [cvpZ z] is computed on every string (Pnp968), so by comp_of_cfT (Pnp260) and
  inP_of_comp (Pnp262) a single register program decides cvpZ within a polynomial number of steps;
  on circuit descriptions enc xl (encD C o) the language is the value of wire o of C).

    * cvp_inP, cvp_inP_enc.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp968
import found.Pnp262

namespace Found.Pnp971

open Found.Owf4 (InPrm)
open Found.Pnp4 (enc)
open Found.Pnp679 (Circ rdW evalC)
open Found.Pnp760 (encD)
open Found.Pnp968 (cvpZ cvp_enc cf_cvp)

theorem cvp_inP : InPrm cvpZ :=
  Found.Pnp262.inP_of_comp (fun z => [cvpZ z]) (Found.Pnp260.comp_of_cfT _ cf_cvp)

theorem cvp_inP_enc : InPrm cvpZ /\
    forall (xl : List Bool) (C : Circ) (o : Nat), cvpZ (enc xl (encD C o)) = rdW (evalC (rdW xl) C) o :=
  ⟨cvp_inP, cvp_enc⟩

end Found.Pnp971

#print axioms Found.Pnp971.cvp_inP
#print axioms Found.Pnp971.cvp_inP_enc
