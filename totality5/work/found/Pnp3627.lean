/-
  T330 piece 3627. found/Pnp3627 -- H67 route (i), step 8f-8g (path P6, wrapping): the seven component programs of the
  seedless decider, fixed once for all input lengths.
  Under NPinP (a theorem hypothesis, never an axiom) there are closed register programs for the step (stepH6), the
  round update (h2), the start states hKz a and hVz a of Pnp3620, the prep hPf and, for every length k at once, the scan
  hFs (zs k) and the final query hOq (zs k) (progs). The two start-state definitions Sn3455.v0F and Sl3455.v0F agree
  (v0F_eq), so the start state of Pnp3619 is the one of the decider's run theorems.
    * v0F_eq, cl_rmd, progs.
  CIC dependence: none.
-/
import found.Pnp3626
import found.Pnp3620
import found.Pnp3619
import found.Sl3594
import found.Sl3562
import found.Pnp3587
namespace Found.Pnp3627
set_option autoImplicit false
open Found.Pnp3 (PE)
open Found.Pnp20 (Ins)
open Found.Pnp3352 (CompRMD)
open Found.Pnp2367 (closedB)
open Found.Pnp625 (zs)

theorem v0F_eq (n Lq l M hh : Nat) (g : Nat -> List (List Bool)) (k : Nat) (P0 : List (Prod (List Bool) Bool)) :
    Found.Sn3455.v0F n Lq l M hh g k P0 = Found.Sl3455.v0F n Lq l M hh g k P0 := rfl

/-- a register program can be taken closed. -/
theorem cl_rmd (P : List Bool -> Prop) (h : List Bool -> List Bool)
    (c : Exists fun F : List Ins => Exists fun e : PE => CompRMD P F e h) :
    Exists fun F : List Ins => Exists fun e : PE => closedB F.length F = true /\ CompRMD P F e h :=
  match c with
  | ⟨F, e, hF⟩ => ⟨_, e, Found.Pnp3587.closed_clamp F, Found.Pnp3587.comp_clamp P F e h hF⟩

/-- **the seven programs, fixed for all input lengths.** -/
theorem progs (a : Nat) (hp : Found.Pnp3035.NPinP) :
    Exists fun FK : List Ins => Exists fun eK : PE => Exists fun FV : List Ins => Exists fun eV : PE =>
    Exists fun F : List Ins => Exists fun e : PE => Exists fun F2 : List Ins => Exists fun e2 : PE =>
    Exists fun FP : List Ins => Exists fun eP : PE => Exists fun FF : List Ins => Exists fun eF : PE =>
    Exists fun FO : List Ins => Exists fun eO : PE =>
      (closedB FK.length FK = true /\ closedB FV.length FV = true /\ closedB F.length F = true /\
        closedB F2.length F2 = true /\ closedB FP.length FP = true /\ closedB FF.length FF = true /\
        closedB FO.length FO = true) /\
      CompRMD Found.Pnp3620.PU FK eK (Found.Pnp3620.hKz a) /\ CompRMD Found.Pnp3620.PU FV eV (Found.Pnp3620.hVz a) /\
      CompRMD Found.Sl3436.StIn6 F e Found.Sl3436.stepH6 /\ CompRMD (fun _ => True) F2 e2 Found.Sl3440.h2 /\
      CompRMD Found.Sl3562.InR FP eP Found.Sl3562.hPf /\
      (forall k : Nat, CompRMD (Found.Sl3591.ScanIn k) FF eF (Found.Sl3557.hFs (zs k)) /\
        CompRMD (Found.Sl3591.ScanIn k) FO eO (Found.Sn3565.hOq (zs k))) :=
  match cl_rmd _ _ (Found.Pnp3620.rmd_K a), cl_rmd _ _ (Found.Pnp3620.rmd_V a), cl_rmd _ _ (Found.Sn3455.rmd_step hp),
      cl_rmd _ _ Found.Sl3455.rmd_h2,
      cl_rmd _ _ (Found.Pnp3352.rm_of_cf Found.Sl3562.InR Found.Sl3562.hPf (Found.Sl3562.cf_hPf hp)),
      Found.Sl3594.uniform_fin hp with
  | ⟨FK, eK, cK, hK⟩, ⟨FV, eV, cV, hV⟩, ⟨F, e, c1, h1⟩, ⟨F2, e2, c2, h2'⟩, ⟨FP, eP, cP, hP⟩,
    ⟨FF, eF, FO, eO, cF, cO, hFO⟩ =>
    ⟨FK, eK, FV, eV, F, e, F2, e2, FP, eP, FF, eF, FO, eO, ⟨cK, cV, c1, c2, cP, cF, cO⟩, hK, hV, h1, h2', hP, hFO⟩

end Found.Pnp3627

#print axioms Found.Pnp3627.v0F_eq
#print axioms Found.Pnp3627.cl_rmd
#print axioms Found.Pnp3627.progs
