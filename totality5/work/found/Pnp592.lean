/-
  T330 piece 592. found/Pnp592 -- #SAT for layered circuits of constant depth on the IMP-style tree
  (route W, algorithmic side: Pnp559.cntK with the IMP-style tree of Pnp590/591 in place of the
  adaptive tree, so that the leaves are counted by Pnp589.leaf_avgQ with no factor 2^m).

  cntQ n k fuel t b f rho counts a layered circuit of depth t: at depth 0 by the sequence tree of
  Pnp506, at depth t + 1 by the sum over the leaves of the IMP-style tree of the leaf DNFs
  (Pnp591.sumQT) of the count of the step circuit (Pnp558.stepL) on each leaf. With fuel at least n
  it is exact (cntQ_count):
      cntQ n k fuel t b f rho = cmp (evC . f) n rho.
    * cntQ, cntQ_count.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp591
import found.Pnp559

namespace Found.Pnp592

open Found.Pnp329 (ext)
open Found.Pnp335 (cmp)
open Found.Pnp383 (LC evC)
open Found.Pnp384 (Lay)
open Found.Pnp385 (lvD)
open Found.Pnp387 (AllT)
open Found.Pnp391 (InS inS_negT)
open Found.Pnp422 (dtCnt)
open Found.Pnp426 (seqT cons_of_ext)
open Found.Pnp461 (kd pre)
open Found.Pnp465 (allT_neg)
open Found.Pnp506 (leafF base_count resp_evC cons_ext_self)
open Found.Pnp558 (stepL stepL_any)
open Found.Pnp559 (stepL_allT cmp_on)
open Found.Pnp591 (sumQT sumQT_count)

/-- #SAT on the IMP-style tree. -/
def cntQ (n k fuel : Nat) : Nat -> Bool -> LC -> (Nat -> Option Bool) -> Nat
  | 0, _, f, rho => dtCnt n (seqT (leafF f) (lvD f) rho) rho
  | t + 1, b, f, rho => sumQT (fun Ts s => cntQ n k fuel t b (stepL t b f Ts) s) k fuel (lvD (pre (t + 1) b f)) [] rho

/-- The counting algorithm on IMP-style trees is exact. -/
theorem cntQ_count (n k fuel : Nat) (hfu : n <= fuel) : forall (t : Nat) (b : Bool) (f : LC) (rho : Nat -> Option Bool),
    Lay t b f -> AllT (InS (fun x => x < n)) f -> cntQ n k fuel t b f rho = cmp (fun a => evC a f) n rho
  | 0, _, f, rho, _, hs => base_count n f hs rho
  | t + 1, b, f, rho, hl, hs => by
    have hp : AllT (InS (fun x => x < n)) (pre (t + 1) b f) := by
      unfold pre
      cases kd (t + 1) b with
      | true => exact hs
      | false => exact allT_neg _ (fun t h => inS_negT _ t h) f hs
    refine sumQT_count (fun a => evC a f) (resp_evC f) n _ k fuel hfu (lvD (pre (t + 1) b f)) [] [] rho hp True.intro
      True.intro ?_
    intro sigma Ts _ hF hT
    have hst := stepL_any k t b f hl Ts sigma hF
    show cntQ n k fuel t b (stepL t b f Ts) sigma = _
    rw [cntQ_count n k fuel hfu t b (stepL t b f Ts) sigma hst.1 (stepL_allT n k t b f hl hs Ts hT sigma hF)]
    exact cmp_on _ _ n sigma (fun r hr => hst.2 (ext r) (cons_of_ext (ext r) sigma r hr (cons_ext_self r)))

end Found.Pnp592

#print axioms Found.Pnp592.cntQ_count
