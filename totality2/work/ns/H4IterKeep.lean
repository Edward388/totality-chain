/-
  ns/H4IterKeep.lean — T37 goal G795cnR3-L-7d-2d-3 (the Picard iterates of the CN step keep the H^4 ball): for the
  linear Crank-Nicolson step b' - a = h(-nu w (b' + a) + F) whose force is the nonlinear term at the previous iterate,
  sum w3 |F|^2 <= sum w3 |Nl(b + a)|^2, with B4 = sum w w3 |.|^2, B5 = sum w^2 w3 |.|^2 and c = c4 iota^2:
    h4_step_ba     2nu B4(b') + h nu^2 B5(b' + a) <= 2nu B4(a) + h c B5(b + a) B4(b + a)
    h4_iter_keep   if 2nu B4(b) + h nu^2 B5(b + a) <= 2 (2nu B4(a)) and 12 c B4(a) <= nu^2, then
                   2nu (2nu B4(b') + h nu^2 B5(b' + a)) <= 2nu (2 (2nu B4(a)))
  so every Picard iterate stays in the ball, under a condition on the start state a only. The second statement is one
  exact linear combination of the step, the ball, ns/B4Par (B4(b + a) <= 2B4(b) + 2B4(a)) and the smallness.
  Lean 4 core plus ns/H4StepCN, ns/B4Par. Proofs by hand.
-/
import ns.H4StepCN
import ns.B4Par

namespace H4IterKeep
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGalerkin EnstGlobal CFLStep CFLGlobal EventSmall EventReg
  EventH2 ForceH4 EnstStepV

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
/-- **The H^4 step of one linear Crank-Nicolson step with the force taken at b + a.** -/
theorem h4_step_ba (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1)
    (ι h ν : R) (hh : O.nn h) (a a' b F : I → V3 R)
    (hF : Le K O.toCone (lsum K (fun r => K.mul (w3 K kz r) (dot3 K (F r) (F r))) l)
      (lsum K (fun r => K.mul (w3 K kz r) (dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (fun q => add3 K (b q) (a q)) (fun q => add3 K (b q) (a q)) r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (fun q => add3 K (b q) (a q)) (fun q => add3 K (b q) (a q)) r))) l))
    (st0 : ∀ r, PlanarCN.StepV K h ν (wt K kz r) (a' r) (a r) (F r)) :
    Le K O.toCone (K.add (K.mul (K.add ν ν) (lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (a' p) (a' p))) l)) (K.mul (K.mul h (K.mul ν ν)) (lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (w3 K kz p)) (dot3 K (add3 K (a' p) (a p)) (add3 K (a' p) (a p)))) l)))
      (K.add (K.mul (K.add ν ν) (lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (a p) (a p))) l)) (K.mul (K.mul h (K.mul (EnstH4.c4 K) (K.mul ι ι))) (K.mul (lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (w3 K kz p)) (dot3 K (add3 K (b p) (a p)) (add3 K (b p) (a p)))) l) (lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (add3 K (b p) (a p)) (add3 K (b p) (a p)))) l)))) := by
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have hw3 : ∀ r, O.nn (w3 K kz r) := fun r => O.nn_mul _ _ (O.nn_sq _) (hw r)
  have st := CNYoungV.cn_young_v K O.toCone (wt K kz) (w3 K kz) hw3 h ν hh a a' F st0 l
  have fh := force_h4 K O inv mul_inv h10 l kz hd h1 ι (fun r => add3 K (b r) (a r)) (fun r => add3 K (b r) (a r))
  rw [EnstH4.B5form K kz l (fun r => add3 K (b r) (a r)), EnstH4.B4form K kz l (fun r => add3 K (b r) (a r))] at fh
  have hS0 := EnstH4.S0f_le K O inv mul_inv h10 l kz hd h1 M hM
  have hS1 := EnstH4.S1f_le K O inv mul_inv h10 l kz hd h1 M hM
  have hZB := EnstH4.Z_le_B4 K O kz h1 l (fun r => add3 K (b r) (a r))
  have nB4 : O.nn (lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (add3 K (b p) (a p)) (add3 K (b p) (a p)))) l) :=
    lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (O.nn_mul _ _ (hw p) (hw3 p)) (dot3_nn K O.toCone _)) l
  have nB5 : O.nn (lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (w3 K kz p)) (dot3 K (add3 K (b p) (a p)) (add3 K (b p) (a p)))) l) :=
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
  generalize lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (add3 K (b p) (a p)) (add3 K (b p) (a p)))) l = B4
  generalize lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (w3 K kz p)) (dot3 K (add3 K (b p) (a p)) (add3 K (b p) (a p)))) l = B5
  generalize castN K 135 = c
  generalize k32 K = e32
  generalize EnstH4.k27 K = e27
  lib_ring


include mul_inv h10 in
/-- **The Picard iterate b' of the CN step stays in the H^4 ball 2nu B4 + h nu^2 B5 <= 2 (2nu B4(a)).** -/
theorem h4_iter_keep (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1)
    (ι h ν : R) (hh : O.nn h) (hν : O.nn ν) (a a' b F : I → V3 R)
    (hF : Le K O.toCone (lsum K (fun r => K.mul (w3 K kz r) (dot3 K (F r) (F r))) l)
      (lsum K (fun r => K.mul (w3 K kz r) (dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (fun q => add3 K (b q) (a q)) (fun q => add3 K (b q) (a q)) r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (fun q => add3 K (b q) (a q)) (fun q => add3 K (b q) (a q)) r))) l))
    (st0 : ∀ r, PlanarCN.StepV K h ν (wt K kz r) (a' r) (a r) (F r))
    (hball : Le K O.toCone (K.add (K.mul (K.add ν ν) (lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (b p) (b p))) l))
        (K.mul (K.mul h (K.mul ν ν)) (lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (w3 K kz p)) (dot3 K (add3 K (b p) (a p)) (add3 K (b p) (a p)))) l)))
      (K.mul (K.add K.one K.one) (K.mul (K.add ν ν) (lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (a p) (a p))) l))))
    (hsmall : Le K O.toCone (K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add (K.add K.one K.one) (K.add K.one K.one))))
        (K.mul (K.mul (EnstH4.c4 K) (K.mul ι ι)) (lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (a p) (a p))) l))) (K.mul ν ν)) :
    Le K O.toCone (K.mul (K.add ν ν) (K.add (K.mul (K.add ν ν) (lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (a' p) (a' p))) l))
        (K.mul (K.mul h (K.mul ν ν)) (lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (w3 K kz p)) (dot3 K (add3 K (a' p) (a p)) (add3 K (a' p) (a p)))) l))))
      (K.mul (K.add ν ν) (K.mul (K.add K.one K.one) (K.mul (K.add ν ν) (lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (a p) (a p))) l)))) := by
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have hw3 : ∀ r, O.nn (w3 K kz r) := fun r => O.nn_mul _ _ (O.nn_sq _) (hw r)
  have st := h4_step_ba K O inv mul_inv h10 l kz hd h1 M hM ι h ν hh a a' b F hF st0
  have par := B4Par.b4_par K O l (fun p => K.mul (wt K kz p) (w3 K kz p)) (fun p => O.nn_mul _ _ (hw p) (hw3 p)) a b
  have nB4b : O.nn (lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (b p) (b p))) l) :=
    lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (O.nn_mul _ _ (hw p) (hw3 p)) (dot3_nn K O.toCone _)) l
  have nB5 : O.nn (lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (w3 K kz p)) (dot3 K (add3 K (b p) (a p)) (add3 K (b p) (a p)))) l) :=
    lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (O.nn_mul _ _ (O.nn_sq _) (hw3 p)) (dot3_nn K O.toCone _)) l
  have nc : O.nn (K.mul (EnstH4.c4 K) (K.mul ι ι)) :=
    O.nn_mul _ _ (O.nn_mul _ _ (ForceH4.nn32 K O) (O.nn_add _ _ (O.nn_mul _ _ (EnstH4.nn27 K O) (RatModel.nn_cast K O.toCone 135)) (RatModel.nn_cast K O.toCone 135))) (O.nn_sq ι)
  generalize K.mul (EnstH4.c4 K) (K.mul ι ι) = c at st hsmall nc
  generalize lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (a p) (a p))) l = Ba at st par hball hsmall ⊢
  generalize lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (b p) (b p))) l = Bb at par hball nB4b
  generalize lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (add3 K (b p) (a p)) (add3 K (b p) (a p)))) l = Bu at st par
  generalize lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (w3 K kz p)) (dot3 K (add3 K (b p) (a p)) (add3 K (b p) (a p)))) l = Cu at st hball nB5
  generalize lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (a' p) (a' p))) l = Bp at st ⊢
  generalize lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (w3 K kz p)) (dot3 K (add3 K (a' p) (a p)) (add3 K (a' p) (a p)))) l = Cp at st ⊢
  match st, hball, par, hsmall with
  | ⟨d1, n1, e1⟩, ⟨d2, n2, e2⟩, ⟨d3, n3, e3⟩, ⟨d4, n4, e4⟩ =>
    have nhc : O.nn (K.mul (K.mul h c) Cu) := O.nn_mul _ _ (O.nn_mul _ _ hh nc) nB5
    have one := RatModel.nn_one' K O.toCone
    have two : O.nn (K.add K.one K.one) := O.nn_add _ _ one one
    have k : K.add (K.add (K.mul (K.add ν ν) (K.add (K.mul (K.add ν ν) Bp) (K.mul (K.mul h (K.mul ν ν)) Cp))) (K.add (K.add (K.add (K.add (K.add (K.add
        (K.mul (K.mul (K.add K.one K.one) (K.mul ν ν)) Bb)
        (K.mul ν d2))
        (K.mul (K.mul (K.mul h ν) Cu) d4))
        (K.mul (K.mul (K.add K.one K.one) (K.mul (K.mul h (K.mul ν ν)) Cu)) (K.mul (K.mul h c) Cu)))
        (K.mul (K.mul (K.add K.one K.one) (K.mul (K.mul h c) Cu)) d2))
        (K.mul (K.mul (K.add K.one K.one) ν) (K.mul (K.mul (K.mul h c) Cu) d3)))
        (K.mul (K.mul (K.add K.one K.one) ν) d1))) (K.add (K.add (K.add (K.mul (K.add ν ν) (K.add (K.mul (K.add ν ν) Ba) (K.mul (K.mul h c) (K.mul Cu Bu)))) (K.mul (K.add (K.mul (K.add K.one K.one) (K.mul (K.mul h c) Cu)) ν) (K.mul (K.add K.one K.one) (K.mul (K.add ν ν) Ba)))) (K.mul (K.mul (K.mul (K.add K.one K.one) ν) (K.mul (K.mul h c) Cu)) (K.add (K.mul (K.add K.one K.one) Bb) (K.mul (K.add K.one K.one) Ba)))) (K.mul (K.mul (K.mul h ν) Cu) (K.mul ν ν))) = K.add (K.mul (K.add ν ν) (K.mul (K.add K.one K.one) (K.mul (K.add ν ν) Ba))) (K.add (K.add (K.add (K.mul (K.add ν ν) (K.add (K.add (K.mul (K.add ν ν) Bp) (K.mul (K.mul h (K.mul ν ν)) Cp)) d1)) (K.mul (K.add (K.mul (K.add K.one K.one) (K.mul (K.mul h c) Cu)) ν) (K.add (K.add (K.mul (K.add ν ν) Bb) (K.mul (K.mul h (K.mul ν ν)) Cu)) d2))) (K.mul (K.mul (K.mul (K.add K.one K.one) ν) (K.mul (K.mul h c) Cu)) (K.add Bu d3))) (K.mul (K.mul (K.mul h ν) Cu) (K.add (K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add (K.add K.one K.one) (K.add K.one K.one)))) (K.mul c Ba)) d4))) := by lib_ring
    rw [e1, e2, e3, e4] at k
    refine ⟨(K.add (K.add (K.add (K.add (K.add (K.add
        (K.mul (K.mul (K.add K.one K.one) (K.mul ν ν)) Bb)
        (K.mul ν d2))
        (K.mul (K.mul (K.mul h ν) Cu) d4))
        (K.mul (K.mul (K.add K.one K.one) (K.mul (K.mul h (K.mul ν ν)) Cu)) (K.mul (K.mul h c) Cu)))
        (K.mul (K.mul (K.add K.one K.one) (K.mul (K.mul h c) Cu)) d2))
        (K.mul (K.mul (K.add K.one K.one) ν) (K.mul (K.mul (K.mul h c) Cu) d3)))
        (K.mul (K.mul (K.add K.one K.one) ν) d1)), ?_, ?_⟩
    · exact O.nn_add _ _ (O.nn_add _ _ (O.nn_add _ _ (O.nn_add _ _ (O.nn_add _ _ (O.nn_add _ _
        (O.nn_mul _ _ (O.nn_mul _ _ two (O.nn_sq ν)) nB4b)
        (O.nn_mul _ _ hν n2))
        (O.nn_mul _ _ (O.nn_mul _ _ (O.nn_mul _ _ hh hν) nB5) n4))
        (O.nn_mul _ _ (O.nn_mul _ _ two (O.nn_mul _ _ (O.nn_mul _ _ hh (O.nn_sq ν)) nB5)) nhc))
        (O.nn_mul _ _ (O.nn_mul _ _ two nhc) n2))
        (O.nn_mul _ _ (O.nn_mul _ _ two hν) (O.nn_mul _ _ nhc n3)))
        (O.nn_mul _ _ (O.nn_mul _ _ two hν) n1)
    · calc K.add (K.mul (K.add ν ν) (K.add (K.mul (K.add ν ν) Bp) (K.mul (K.mul h (K.mul ν ν)) Cp))) (K.add (K.add (K.add (K.add (K.add (K.add
        (K.mul (K.mul (K.add K.one K.one) (K.mul ν ν)) Bb)
        (K.mul ν d2))
        (K.mul (K.mul (K.mul h ν) Cu) d4))
        (K.mul (K.mul (K.add K.one K.one) (K.mul (K.mul h (K.mul ν ν)) Cu)) (K.mul (K.mul h c) Cu)))
        (K.mul (K.mul (K.add K.one K.one) (K.mul (K.mul h c) Cu)) d2))
        (K.mul (K.mul (K.add K.one K.one) ν) (K.mul (K.mul (K.mul h c) Cu) d3)))
        (K.mul (K.mul (K.add K.one K.one) ν) d1))
          = K.add (K.add (K.add (K.mul (K.add ν ν) (K.add (K.mul (K.add ν ν) Bp) (K.mul (K.mul h (K.mul ν ν)) Cp))) (K.add (K.add (K.add (K.add (K.add (K.add
        (K.mul (K.mul (K.add K.one K.one) (K.mul ν ν)) Bb)
        (K.mul ν d2))
        (K.mul (K.mul (K.mul h ν) Cu) d4))
        (K.mul (K.mul (K.add K.one K.one) (K.mul (K.mul h (K.mul ν ν)) Cu)) (K.mul (K.mul h c) Cu)))
        (K.mul (K.mul (K.add K.one K.one) (K.mul (K.mul h c) Cu)) d2))
        (K.mul (K.mul (K.add K.one K.one) ν) (K.mul (K.mul (K.mul h c) Cu) d3)))
        (K.mul (K.mul (K.add K.one K.one) ν) d1))) (K.add (K.add (K.add (K.mul (K.add ν ν) (K.add (K.mul (K.add ν ν) Ba) (K.mul (K.mul h c) (K.mul Cu Bu)))) (K.mul (K.add (K.mul (K.add K.one K.one) (K.mul (K.mul h c) Cu)) ν) (K.mul (K.add K.one K.one) (K.mul (K.add ν ν) Ba)))) (K.mul (K.mul (K.mul (K.add K.one K.one) ν) (K.mul (K.mul h c) Cu)) (K.add (K.mul (K.add K.one K.one) Bb) (K.mul (K.add K.one K.one) Ba)))) (K.mul (K.mul (K.mul h ν) Cu) (K.mul ν ν)))) (K.neg (K.add (K.add (K.add (K.mul (K.add ν ν) (K.add (K.mul (K.add ν ν) Ba) (K.mul (K.mul h c) (K.mul Cu Bu)))) (K.mul (K.add (K.mul (K.add K.one K.one) (K.mul (K.mul h c) Cu)) ν) (K.mul (K.add K.one K.one) (K.mul (K.add ν ν) Ba)))) (K.mul (K.mul (K.mul (K.add K.one K.one) ν) (K.mul (K.mul h c) Cu)) (K.add (K.mul (K.add K.one K.one) Bb) (K.mul (K.add K.one K.one) Ba)))) (K.mul (K.mul (K.mul h ν) Cu) (K.mul ν ν)))) := by lib_ring
        _ = K.add (K.add (K.mul (K.add ν ν) (K.mul (K.add K.one K.one) (K.mul (K.add ν ν) Ba))) (K.add (K.add (K.add (K.mul (K.add ν ν) (K.add (K.mul (K.add ν ν) Ba) (K.mul (K.mul h c) (K.mul Cu Bu)))) (K.mul (K.add (K.mul (K.add K.one K.one) (K.mul (K.mul h c) Cu)) ν) (K.mul (K.add K.one K.one) (K.mul (K.add ν ν) Ba)))) (K.mul (K.mul (K.mul (K.add K.one K.one) ν) (K.mul (K.mul h c) Cu)) (K.add (K.mul (K.add K.one K.one) Bb) (K.mul (K.add K.one K.one) Ba)))) (K.mul (K.mul (K.mul h ν) Cu) (K.mul ν ν)))) (K.neg (K.add (K.add (K.add (K.mul (K.add ν ν) (K.add (K.mul (K.add ν ν) Ba) (K.mul (K.mul h c) (K.mul Cu Bu)))) (K.mul (K.add (K.mul (K.add K.one K.one) (K.mul (K.mul h c) Cu)) ν) (K.mul (K.add K.one K.one) (K.mul (K.add ν ν) Ba)))) (K.mul (K.mul (K.mul (K.add K.one K.one) ν) (K.mul (K.mul h c) Cu)) (K.add (K.mul (K.add K.one K.one) Bb) (K.mul (K.add K.one K.one) Ba)))) (K.mul (K.mul (K.mul h ν) Cu) (K.mul ν ν)))) := by rw [k]
        _ = K.mul (K.add ν ν) (K.mul (K.add K.one K.one) (K.mul (K.add ν ν) Ba)) := by lib_ring

end Gen
end H4IterKeep

#print axioms H4IterKeep.h4_step_ba
#print axioms H4IterKeep.h4_iter_keep
