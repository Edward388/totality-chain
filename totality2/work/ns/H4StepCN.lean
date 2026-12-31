/-
  ns/H4StepCN.lean — T37 goal G795cnR3-L-7d-2b (the Crank-Nicolson form of the higher event chain): the H^4 step of
  ns/EventH5.h4_step for one Crank-Nicolson step instead of one backward-Euler step, over an ordered field. For
  a' - a = h(-nu w (a' + a) + F) on every mode (PlanarCN.StepV, w = |k|^2) with the midpoint nonlinear term F bounded
  in the w^3-weighted sum by the triad sum Nl(s, s), s = a' + a:
      2nu B4(a') + h nu^2 B5(s) <= 2nu B4(a) + h (c4 iota^2) B5(s) B4(s),
  B4(u) = sum w^4|u|^2, B5(u) = sum w^5|u|^2 (ns/CNYoungV.cn_young_v with V = w^3, then the force bound
  ForceH4.force_h4 at the midpoint sum, as in h4_step). The dissipation and the force both sit on s.
    h4_step_cn
  Lean 4 core plus ns/EventH5, ns/CNYoungV. Proofs by hand.
-/
import ns.EventH5
import ns.CNYoungV

namespace H4StepCN
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGalerkin EnstGlobal CFLStep CFLGlobal EventSmall EventReg
  EventH2 ForceH4 EnstStepV

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
/-- **The H^4 step of one Crank-Nicolson step.** -/theorem h4_step_cn (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1)
    (ι h ν : R) (hh : O.nn h) (a a' F : I → V3 R)
    (hF : Le K O.toCone (lsum K (fun r => K.mul (w3 K kz r) (dot3 K (F r) (F r))) l)
      (lsum K (fun r => K.mul (w3 K kz r) (dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (fun q => add3 K (a' q) (a q)) (fun q => add3 K (a' q) (a q)) r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (fun q => add3 K (a' q) (a q)) (fun q => add3 K (a' q) (a q)) r))) l))
    (st0 : ∀ r, PlanarCN.StepV K h ν (wt K kz r) (a' r) (a r) (F r)) :
    Le K O.toCone (K.add (K.mul (K.add ν ν) (lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (a' p) (a' p))) l)) (K.mul (K.mul h (K.mul ν ν)) (lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (w3 K kz p)) (dot3 K (add3 K (a' p) (a p)) (add3 K (a' p) (a p)))) l)))
      (K.add (K.mul (K.add ν ν) (lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (a p) (a p))) l)) (K.mul (K.mul h (K.mul (EnstH4.c4 K) (K.mul ι ι))) (K.mul (lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (w3 K kz p)) (dot3 K (add3 K (a' p) (a p)) (add3 K (a' p) (a p)))) l) (lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (add3 K (a' p) (a p)) (add3 K (a' p) (a p)))) l)))) := by
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have hw3 : ∀ r, O.nn (w3 K kz r) := fun r => O.nn_mul _ _ (O.nn_sq _) (hw r)
  have st := CNYoungV.cn_young_v K O.toCone (wt K kz) (w3 K kz) hw3 h ν hh a a' F st0 l
  have fh := force_h4 K O inv mul_inv h10 l kz hd h1 ι (fun r => add3 K (a' r) (a r)) (fun r => add3 K (a' r) (a r))
  rw [EnstH4.B5form K kz l (fun r => add3 K (a' r) (a r)), EnstH4.B4form K kz l (fun r => add3 K (a' r) (a r))] at fh
  have hS0 := EnstH4.S0f_le K O inv mul_inv h10 l kz hd h1 M hM
  have hS1 := EnstH4.S1f_le K O inv mul_inv h10 l kz hd h1 M hM
  have hZB := EnstH4.Z_le_B4 K O kz h1 l (fun r => add3 K (a' r) (a r))
  have nB4 : O.nn (lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (add3 K (a' p) (a p)) (add3 K (a' p) (a p)))) l) :=
    lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (O.nn_mul _ _ (hw p) (hw3 p)) (dot3_nn K O.toCone _)) l
  have nB5 : O.nn (lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (w3 K kz p)) (dot3 K (add3 K (a' p) (a p)) (add3 K (a' p) (a p)))) l) :=
    lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (O.nn_mul _ _ (O.nn_sq _) (hw3 p)) (dot3_nn K O.toCone _)) l
  have nS1 : O.nn (lsum K (fun p => K.mul (K.mul (q5 K (ForceTwoScale.ivn K inv kz p)) (q5 K (ForceTwoScale.ivn K inv kz p))) (w3 K kz p)) l) :=
    lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (O.nn_sq _) (hw3 p)) l
  have i1 := TruncRate.mm K O _ _ _ _ nS1 nB4 hS1 hZB
  have i2 := ForceSob.le_mul_right' K O.toCone hS0 nB4
  have inner := le_mul_nn K O.toCone _ _ _ (nn32 K O) (le_add' K O.toCone _ _ _ _ i1 i2)
  have b1 := le_trans' K O.toCone _ _ _ hF fh
  have b2 := le_trans' K O.toCone _ _ _ b1 (le_mul_nn K O.toCone _ _ _ (O.nn_sq ι) (le_mul_nn K O.toCone _ _ _ nB5 inner))
  have hb := le_mul_nn K O.toCone h _ _ hh b2
  have st2 := le_trans' K O.toCone _ _ _ st (le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone _) hb)
  refine le_trans' K O.toCone _ _ _ st2 ⟨K.zero, O.nn_zero, ?_⟩
  unfold EnstH4.c4
  generalize lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (add3 K (a' p) (a p)) (add3 K (a' p) (a p)))) l = B4
  generalize lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (w3 K kz p)) (dot3 K (add3 K (a' p) (a p)) (add3 K (a' p) (a p)))) l = B5
  generalize castN K 135 = c
  generalize k32 K = e32
  generalize EnstH4.k27 K = e27
  lib_ring

end Gen
end H4StepCN

#print axioms H4StepCN.h4_step_cn
