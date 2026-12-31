/-
  T330 piece 3354. found/Pnp3354 -- H67 route (i), near-linear decider, step (b1) of the scan plan: calling a small
  program inside the scan with an explicit step bound.
  Owf170.call_out runs a program I relocated to the registers from s on with a unary clock of m steps, moves its output
  into a register U and clears its registers and the clock, within callB |y| m (maxR I + 17) steps. When I computes h
  on a domain within pe e |y| steps (CompRMD of Pnp3352) and the clock is long enough, m >= pe e |y|, the result in U
  is exactly h y (call_comp, from res_of_runs of Owf125). So inside a scan over the table, one call of a small
  computation costs a polynomial in the length of its own input and the clock, not in N.
    * res_of_rmd, call_comp.
  CIC dependence: none.
-/
import found.Pnp3352
import found.Owf170
namespace Found.Pnp3354
set_option autoImplicit false
open Found.Pnp3 (PE pe)
open Found.Pnp20 (Ins move)
open Found.Pnp21 (Frag Runs)
open Found.Pnp59 (inpR)
open Found.Pnp67 (relocP)
open Found.Owf4 (resRM)
open Found.Owf126 (onesC)
open Found.Owf127 (maxR)
open Found.Owf129 (Sub)
open Found.Owf162 (blkF)
open Found.Owf169 (clrA rng)
open Found.Owf170 (e1 callB optL)
open Found.Pnp3352 (CompRMD)

/-- **a program with a step bound gives its value with any longer clock.** -/
theorem res_of_rmd (P : List Bool -> Prop) (F : List Ins) (e : PE) (h : List Bool -> List Bool) (hF : CompRMD P F e h)
    (y : List Bool) (hy : P y) (m : Nat) (hm : pe e y.length <= m) : resRM F m y = some (h y) :=
  match hF y hy with
  | Exists.intro N (Exists.intro z hz) =>
    (Found.Owf125.res_of_runs F N m y z hz.2.1 (Nat.le_trans hz.1 hm)).trans (congrArg some hz.2.2.2)

/-- **one clocked call of a small computation: its value lands in U within callB |y| m (maxR F + 17) steps.** -/
theorem call_comp (P : List Bool -> Prop) (F : List Ins) (e : PE) (h : List Bool -> List Bool) (hF : CompRMD P F e h)
    (prog : List Ins) (o C s T U : Nat)
    (hCs : C < s) (hTs : T < s) (hUs : U < s)
    (hCT : Nat.beq C T = false) (hCU : Nat.beq C U = false) (hTU : Nat.beq T U = false)
    (hb : Sub prog o (blkF o C (relocP s F).length (e1 o s F + 10) 0 (relocP s F)))
    (hm1 : Frag prog (e1 o s F) (move (16 + s) T))
    (hm2 : Frag prog (e1 o s F + 5) (move T U))
    (hc : Sub prog (e1 o s F + 10) (clrA (e1 o s F + 10) (C :: rng s (maxR F + 17))))
    (m : Nat) (y : List Bool) (hy : P y) (hm : pe e y.length <= m)
    (R : Nat -> List Bool) (hR : forall i, R (i + s) = inpR y i) (hC : R C = onesC m)
    (hT : R T = []) (hU : R U = []) :
    Exists fun N => Exists fun R' => N <= callB y.length m (maxR F + 17) /\
      Runs prog N o R (e1 o s F + 10 + (maxR F + 17 + 1)) R' /\
      R' U = h y /\ (forall d, R' (d + s) = []) /\ R' C = [] /\
      (forall i, i < s -> Nat.beq i C = false -> Nat.beq i U = false -> R' i = R i) :=
  match Found.Owf170.call_out prog o C s T U F hCs hTs hUs hCT hCU hTU hb hm1 hm2 hc m y R hR hC hT hU with
  | Exists.intro N (Exists.intro R' hN) =>
    Exists.intro N (Exists.intro R' (And.intro hN.1 (And.intro hN.2.1
      (And.intro (hN.2.2.1.trans (congrArg optL (res_of_rmd P F e h hF y hy m hm))) hN.2.2.2))))

end Found.Pnp3354

#print axioms Found.Pnp3354.res_of_rmd
#print axioms Found.Pnp3354.call_comp
