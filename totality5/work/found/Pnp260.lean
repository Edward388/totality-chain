/-
  T330 piece 260. found/Pnp260 -- the time hierarchy for register machines (route W, W3).

  For every polynomial A, the diagonal language Ldg A x = outBit (dgF A x) is decided by one
  register program within some polynomial number of steps (Pnp258.cf_dgF and Owf446.comp_rm),
  and no register program decides it within pe e steps when pe e <= pe A (Pnp259.diag_ne). In
  particular the polynomial-time register machine languages have no single polynomial bound.
    * comp_of_cfT: a function computed with domain True is Comp;
    * Ldg, ldg_in: Ldg A is decided within a polynomial bound;
    * ldg_out: no decider within pe e <= pe A;
    * rm_hierarchy, p_no_fixed_bound.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp259
import found.Owf446

namespace Found.Pnp260

open Found.Pnp3 (PE pe)
open Found.Pnp20 (Ins)
open Found.Owf4 (DecRM InPrm CompRM outBit)
open Found.Owf219 (CompF)
open Found.Pnp258 (dgF cf_dgF)
open Found.Pnp259 (xD diag_ne)

theorem comp_of_cfT (h : List Bool -> List Bool) (c : CompF (fun _ => True) h) : Found.Owf185.Comp h :=
  match c with
  | Exists.intro Fs (Exists.intro cf hF) =>
    Exists.intro Fs (Exists.intro cf (fun z => hF z (h z) (And.intro True.intro rfl)))

def Ldg (A : PE) (x : List Bool) : Bool := outBit (dgF A x)

theorem dec_of_comp (F : List Ins) (e : PE) (f : List Bool -> List Bool) (hF : CompRM F e f) :
    DecRM F e (fun x => outBit (f x)) := fun x =>
  match hF x with
  | Exists.intro N (Exists.intro y h) =>
    Exists.intro N (Exists.intro y (And.intro h.1 (And.intro h.2.1 (And.intro h.2.2.1 (congrArg outBit h.2.2.2)))))

theorem ldg_in (A : PE) : Exists fun F : List Ins => Exists fun e : PE => DecRM F e (Ldg A) :=
  match Found.Owf446.comp_rm' (dgF A) (comp_of_cfT (dgF A) (cf_dgF A)) with
  | Exists.intro F (Exists.intro e hF) => Exists.intro F (Exists.intro e (dec_of_comp F e (dgF A) hF))

theorem ldg_out (A : PE) (D : List Ins) (e : PE) (hA : forall n, pe e n <= pe A n) :
    DecRM D e (Ldg A) -> False := fun hD =>
  diag_ne D e (Ldg A) hD A hA [] rfl

theorem rm_hierarchy (A : PE) :
    InPrm (Ldg A) /\ forall D e, (forall n, pe e n <= pe A n) -> DecRM D e (Ldg A) -> False :=
  And.intro (ldg_in A) (fun D e hA hD => ldg_out A D e hA hD)

theorem p_no_fixed_bound (A : PE) :
    Exists fun L : List Bool -> Bool => InPrm L /\ forall D e, (forall n, pe e n <= pe A n) -> DecRM D e L -> False :=
  Exists.intro (Ldg A) (rm_hierarchy A)

end Found.Pnp260

#print axioms Found.Pnp260.comp_of_cfT
#print axioms Found.Pnp260.dec_of_comp
#print axioms Found.Pnp260.ldg_in
#print axioms Found.Pnp260.ldg_out
#print axioms Found.Pnp260.rm_hierarchy
#print axioms Found.Pnp260.p_no_fixed_bound
