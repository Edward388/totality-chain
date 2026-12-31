/-
  T330 piece 3639. found/Pnp3639 -- H67 route (i), UConv step u2d: a relocated call of a program known by one run.
  The decider D of a promise decider (UDecP, Pnp3623) is given by its run on each table, with a step bound T |x|, not by
  a function on a domain with a polynomial bound. callT_out reduces this case to callD_out of Pnp3577: on the one-point
  domain {y} with the constant bound B (PE .c B) and the constant function xf 16, the given run is a CompRMD. The block
  leaves the answer xf 16 of D in U, clears the call registers and C, keeps every other register below s, and takes at
  most callD |y| B (maxR D + 17) steps.
    * rmd_one, callT_out.
  Lean 4 core only, proofs by hand, no axioms.
-/
import found.Pnp3577

namespace Found.Pnp3639
set_option autoImplicit false
open Found.Pnp3 (PE pe)
open Found.Pnp20 (Ins Cfg move)
open Found.Pnp21 (Frag Runs)
open Found.Pnp59 (inpR)
open Found.Pnp67 (relocP)
open Found.Pnp68 (Inside)
open Found.Owf127 (maxR)
open Found.Owf129 (Sub)
open Found.Owf169 (clrA rng)
open Found.Pnp3352 (CompRMD)
open Found.Pnp3577 (callD callD_out)

/-- one run with a step bound is a computation on the one-point domain. -/
theorem rmd_one (D : List Ins) (y : List Bool) (n B : Nat) (xf : Nat -> List Bool) (hn : n <= B)
    (hr : Runs D n 0 (inpR y) D.length xf) (hin : Inside D n (Cfg.mk 0 (inpR y))) :
    CompRMD (fun z => z = y) D (.c B) (fun _ => xf 16) := fun z hz => by
  subst hz
  exact ⟨n, xf, hn, hr, hin, rfl⟩

/-- **a relocated call of a program known by one run leaves its answer in U.** -/
theorem callT_out (D : List Ins) (y : List Bool) (n B : Nat) (xf : Nat -> List Bool) (hn : n <= B)
    (hr : Runs D n 0 (inpR y) D.length xf) (hin : Inside D n (Cfg.mk 0 (inpR y)))
    (prog : List Ins) (o C s T U : Nat)
    (hCs : C < s) (hTs : T < s) (hUs : U < s)
    (hCT : Nat.beq C T = false) (hCU : Nat.beq C U = false) (hTU : Nat.beq T U = false)
    (hb : Frag prog o (relocP s D))
    (hm1 : Frag prog (o + D.length) (move (16 + s) T))
    (hm2 : Frag prog (o + D.length + 5) (move T U))
    (hc : Sub prog (o + D.length + 10) (clrA (o + D.length + 10) (C :: rng s (maxR D + 17))))
    (R : Nat -> List Bool) (hR : forall i, R (i + s) = inpR y i) (hC : R C = [])
    (hT : R T = []) (hU : R U = []) :
    Exists fun N => Exists fun R' => N <= callD y.length B (maxR D + 17) /\
      Runs prog N o R (o + D.length + 10 + (maxR D + 17 + 1)) R' /\
      R' U = xf 16 /\ (forall d, R' (d + s) = []) /\ R' C = [] /\
      (forall i, i < s -> Nat.beq i C = false -> Nat.beq i U = false -> R' i = R i) :=
  callD_out (fun z => z = y) D (.c B) (fun _ => xf 16) (rmd_one D y n B xf hn hr hin) prog o C s T U hCs hTs hUs
    hCT hCU hTU hb hm1 hm2 hc y rfl R hR hC hT hU

end Found.Pnp3639

#print axioms Found.Pnp3639.rmd_one
#print axioms Found.Pnp3639.callT_out
