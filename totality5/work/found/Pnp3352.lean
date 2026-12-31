/-
  T330 piece 3352. found/Pnp3352 -- H67 route (i), near-linear decider, step (a) of the scan plan: a function computed
  on a domain is one register program with an explicit step bound.
  MagU asks for a decider that runs in N (lg N + 1)^c steps, so the small computations inside each table scan must be
  single register programs whose step count is bounded by a polynomial in the length of their own (small) input.
  Owf446.comp_rm does this for total staged functions. Here the same holds on a domain: if CompF P h (staged programs
  with fuel pe cf |z| on the inputs with P), then the self-clocked program SP Fs cf of Owf446 runs from inpR z, for every
  z with P z, to its end in at most pe (spE |Fs| cf) |z| steps, stays inside the program and leaves h z in register 16
  (rm_of_cf, through sp_res and res_runs of Owf444). This is the ScanBody input of the near-linear plan (PNP_67.md).
    * CompRMD, rm_of_cf.
  CIC dependence: none.
-/
import found.Owf446
import found.Owf219
namespace Found.Pnp3352
set_option autoImplicit false
open Found.Pnp3 (PE pe)
open Found.Pnp20 (Ins Cfg)
open Found.Pnp21 (Runs)
open Found.Pnp59 (inpR)
open Found.Pnp68 (Inside)
open Found.Owf219 (CompF)

/-- h is computed by the one program F with step bound pe e |z| on the inputs with P. -/
def CompRMD (P : List Bool -> Prop) (F : List Ins) (e : PE) (h : List Bool -> List Bool) : Prop :=
  forall z, P z -> Exists fun N => Exists fun y : Nat -> List Bool => N <= pe e z.length /\ Runs F N 0 (inpR z) F.length y /\
    Inside F N (Cfg.mk 0 (inpR z)) /\ y 16 = h z

/-- **a function computed on a domain is one register program with a polynomial step bound there.** -/
theorem rm_of_cf (P : List Bool -> Prop) (h : List Bool -> List Bool) (c : CompF P h) :
    Exists fun F => Exists fun e => CompRMD P F e h :=
  match c with
  | Exists.intro Fs (Exists.intro cf hF) =>
    Exists.intro (Found.Owf446.SP Fs cf) (Exists.intro (Found.Owf446.spE Fs.length cf) (fun z hz =>
      Found.Owf444.res_runs (Found.Owf446.SP Fs cf) (pe (Found.Owf446.spE Fs.length cf) z.length) z (h z)
        (Found.Owf446.sp_res Fs cf z (h z) (hF z (h z) (And.intro hz rfl)) _
          (Nat.le_of_eq (Found.Owf446.spE_pe Fs.length cf z.length).symm))))

end Found.Pnp3352

#print axioms Found.Pnp3352.rm_of_cf
