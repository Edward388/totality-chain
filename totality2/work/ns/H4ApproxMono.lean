/-
  ns/H4ApproxMono.lean — T37 goal G795cnR3-L-7d-2d-5 (the H^4 step of the approximate Crank-Nicolson run): for the
  Picard iterates b_j of ns/H4IterAll (b_{j+1} the linear CN step from a with force at b_j + a), under the smallness
  12 c B4(a) <= nu^2 (c = c4 iota^2), if the last two iterates have comparable H^5 sums,
      h nu^2 B5(b_J + a) <= 2 h nu^2 B5(b_{J+1} + a) + 2 eta,
  then the H^4 size of the approximate step a' = b_{J+1} does not grow beyond eta:
      2 (nu + nu) (nu + nu) B4(b_{J+1}) <= 2 (nu + nu) ((nu + nu) B4(a) + eta)              (h4_approx_mono)
      (nu + nu) B4(b_{J+1}) <= (nu + nu) B4(a) + eta   when 2 /= 0                          (h4_approx_mono')
  One exact linear combination of ns/H4IterKeep.h4_step_ba (with b = b_J), ns/B4Par.b4_par, the iterate bound
  ns/H4IterAll.h4_iter_b4, the smallness and the comparison. The comparison is the remaining open step
  (G795cnR3-L-7d-2d-6: the H^5 sums of successive Picard iterates differ by at most eta).
  Lean 4 core plus ns/H4IterAll. Proofs by hand.
-/
import ns.H4IterAll

namespace H4ApproxMono
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGalerkin EnstGlobal CFLStep CFLGlobal EventSmall EventReg
  EventH2 ForceH4 EnstStepV

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
/-- **The H^4 size of the approximate CN step grows by at most eta (times 2 (nu + nu)).** -/
theorem h4_approx_mono (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1)
    (ι h ν : R) (hh : O.nn h) (hν : O.nn ν) (hν2 : K.add ν ν ≠ K.zero) (a : I → V3 R) (b F : Nat → I → V3 R)
    (hF : ∀ j, Le K O.toCone (lsum K (fun r => K.mul (w3 K kz r) (dot3 K (F j r) (F j r))) l)
      (lsum K (fun r => K.mul (w3 K kz r) (dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (fun q => add3 K (b j q) (a q)) (fun q => add3 K (b j q) (a q)) r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (fun q => add3 K (b j q) (a q)) (fun q => add3 K (b j q) (a q)) r))) l))
    (st : ∀ j r, PlanarCN.StepV K h ν (wt K kz r) (b (j + 1) r) (a r) (F j r))
    (hb0 : Le K O.toCone (K.add (K.mul (K.add ν ν) (lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (b 0 p) (b 0 p))) l))
        (K.mul (K.mul h (K.mul ν ν)) (lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (w3 K kz p)) (dot3 K (add3 K (b 0 p) (a p)) (add3 K (b 0 p) (a p)))) l)))
      (K.mul (K.add K.one K.one) (K.mul (K.add ν ν) (lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (a p) (a p))) l))))
    (hsmall : Le K O.toCone (K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add (K.add K.one K.one) (K.add K.one K.one))))
        (K.mul (K.mul (EnstH4.c4 K) (K.mul ι ι)) (lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (a p) (a p))) l))) (K.mul ν ν))
    (J : Nat) (η : R)
    (hη : Le K O.toCone (K.mul (K.mul h (K.mul ν ν)) (lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (w3 K kz p)) (dot3 K (add3 K (b J p) (a p)) (add3 K (b J p) (a p)))) l))
      (K.add (K.mul (K.add K.one K.one) (K.mul (K.mul h (K.mul ν ν)) (lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (w3 K kz p)) (dot3 K (add3 K (b (J + 1) p) (a p)) (add3 K (b (J + 1) p) (a p)))) l))) (K.mul (K.add K.one K.one) η))) :
    Le K O.toCone (K.mul (K.add K.one K.one) (K.mul (K.add ν ν) (K.mul (K.add ν ν) (lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (b (J + 1) p) (b (J + 1) p))) l))))
      (K.mul (K.add K.one K.one) (K.mul (K.add ν ν) (K.add (K.mul (K.add ν ν) (lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (a p) (a p))) l)) η))) := by
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have hw3 : ∀ r, O.nn (w3 K kz r) := fun r => O.nn_mul _ _ (O.nn_sq _) (hw r)
  have stp := H4IterKeep.h4_step_ba K O inv mul_inv h10 l kz hd h1 M hM ι h ν hh a (b (J + 1)) (b J) (F J) (hF J) (st J)
  have par := B4Par.b4_par K O l (fun p => K.mul (wt K kz p) (w3 K kz p)) (fun p => O.nn_mul _ _ (hw p) (hw3 p)) a (b J)
  have b4 := H4IterAll.h4_iter_b4 K O inv mul_inv h10 l kz hd h1 M hM ι h ν hh hν hν2 a b F hF st hb0 hsmall J
  have nB5 : O.nn (lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (w3 K kz p)) (dot3 K (add3 K (b J p) (a p)) (add3 K (b J p) (a p)))) l) :=
    lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (O.nn_mul _ _ (O.nn_sq _) (hw3 p)) (dot3_nn K O.toCone _)) l
  have nc : O.nn (K.mul (EnstH4.c4 K) (K.mul ι ι)) :=
    O.nn_mul _ _ (O.nn_mul _ _ (ForceH4.nn32 K O) (O.nn_add _ _ (O.nn_mul _ _ (EnstH4.nn27 K O) (RatModel.nn_cast K O.toCone 135)) (RatModel.nn_cast K O.toCone 135))) (O.nn_sq ι)
  generalize K.mul (EnstH4.c4 K) (K.mul ι ι) = c at stp hsmall nc
  generalize lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (a p) (a p))) l = Ba at stp par b4 hsmall ⊢
  generalize lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (b J p) (b J p))) l = Bb at par b4
  generalize lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (add3 K (b J p) (a p)) (add3 K (b J p) (a p)))) l = Bu at stp par
  generalize lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (w3 K kz p)) (dot3 K (add3 K (b J p) (a p)) (add3 K (b J p) (a p)))) l = Cu at stp hη nB5
  generalize lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (b (J + 1) p) (b (J + 1) p))) l = Bp at stp ⊢
  generalize lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (w3 K kz p)) (dot3 K (add3 K (b (J + 1) p) (a p)) (add3 K (b (J + 1) p) (a p)))) l = Cp at stp hη
  match stp, par, b4, hsmall, hη with
  | ⟨d1, n1, e1⟩, ⟨d2, n2, e2⟩, ⟨d3, n3, e3⟩, ⟨d4, n4, e4⟩, ⟨d5, n5, e5⟩ =>
    have nT : O.nn (K.add ν ν) := O.nn_add _ _ hν hν
    have one := RatModel.nn_one' K O.toCone
    have two : O.nn (K.add K.one K.one) := O.nn_add _ _ one one
    have four : O.nn (K.add (K.add K.one K.one) (K.add K.one K.one)) := O.nn_add _ _ two two
    have nH : O.nn (K.mul (K.mul h c) Cu) := O.nn_mul _ _ (O.nn_mul _ _ hh nc) nB5
    have k : K.add (K.add (K.mul (K.add K.one K.one) (K.mul (K.add ν ν) (K.mul (K.add ν ν) Bp))) (K.add (K.add (K.add (K.add (K.mul (K.mul (K.add K.one K.one) (K.add ν ν)) d1) (K.mul (K.mul (K.mul (K.add K.one K.one) (K.add ν ν)) (K.mul (K.mul h c) Cu)) d2))
        (K.mul (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.mul (K.mul h c) Cu)) d3)) (K.mul (K.mul (K.mul (K.add ν ν) h) Cu) d4)) (K.mul (K.add ν ν) d5))) (K.add (K.add (K.add (K.add (K.mul (K.mul (K.add K.one K.one) (K.add ν ν)) (K.add (K.mul (K.add ν ν) Ba) (K.mul (K.mul h c) (K.mul Cu Bu))))
        (K.mul (K.mul (K.mul (K.add K.one K.one) (K.add ν ν)) (K.mul (K.mul h c) Cu)) (K.add (K.mul (K.add K.one K.one) Bb) (K.mul (K.add K.one K.one) Ba))))
        (K.mul (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.mul (K.mul h c) Cu)) (K.mul (K.add K.one K.one) (K.mul (K.add ν ν) Ba))))
        (K.mul (K.mul (K.mul (K.add ν ν) h) Cu) (K.mul ν ν)))
        (K.mul (K.add ν ν) (K.add (K.mul (K.add K.one K.one) (K.mul (K.mul h (K.mul ν ν)) Cp)) (K.mul (K.add K.one K.one) η)))) = K.add (K.mul (K.add K.one K.one) (K.mul (K.add ν ν) (K.add (K.mul (K.add ν ν) Ba) η))) (K.add (K.add (K.add (K.add (K.mul (K.mul (K.add K.one K.one) (K.add ν ν)) (K.add (K.add (K.mul (K.add ν ν) Bp) (K.mul (K.mul h (K.mul ν ν)) Cp)) d1))
        (K.mul (K.mul (K.mul (K.add K.one K.one) (K.add ν ν)) (K.mul (K.mul h c) Cu)) (K.add Bu d2)))
        (K.mul (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.mul (K.mul h c) Cu)) (K.add (K.mul (K.add ν ν) Bb) d3)))
        (K.mul (K.mul (K.mul (K.add ν ν) h) Cu) (K.add (K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add (K.add K.one K.one) (K.add K.one K.one)))) (K.mul c Ba)) d4)))
        (K.mul (K.add ν ν) (K.add (K.mul (K.mul h (K.mul ν ν)) Cu) d5))) := by lib_ring
    rw [e1, e2, e3, e4, e5] at k
    refine ⟨(K.add (K.add (K.add (K.add (K.mul (K.mul (K.add K.one K.one) (K.add ν ν)) d1) (K.mul (K.mul (K.mul (K.add K.one K.one) (K.add ν ν)) (K.mul (K.mul h c) Cu)) d2))
        (K.mul (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.mul (K.mul h c) Cu)) d3)) (K.mul (K.mul (K.mul (K.add ν ν) h) Cu) d4)) (K.mul (K.add ν ν) d5)), ?_, ?_⟩
    · exact O.nn_add _ _ (O.nn_add _ _ (O.nn_add _ _ (O.nn_add _ _ (O.nn_mul _ _ (O.nn_mul _ _ two nT) n1)
        (O.nn_mul _ _ (O.nn_mul _ _ (O.nn_mul _ _ two nT) nH) n2))
        (O.nn_mul _ _ (O.nn_mul _ _ four nH) n3)) (O.nn_mul _ _ (O.nn_mul _ _ (O.nn_mul _ _ nT hh) nB5) n4))
        (O.nn_mul _ _ nT n5)
    · calc K.add (K.mul (K.add K.one K.one) (K.mul (K.add ν ν) (K.mul (K.add ν ν) Bp))) (K.add (K.add (K.add (K.add (K.mul (K.mul (K.add K.one K.one) (K.add ν ν)) d1) (K.mul (K.mul (K.mul (K.add K.one K.one) (K.add ν ν)) (K.mul (K.mul h c) Cu)) d2))
        (K.mul (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.mul (K.mul h c) Cu)) d3)) (K.mul (K.mul (K.mul (K.add ν ν) h) Cu) d4)) (K.mul (K.add ν ν) d5))
          = K.add (K.add (K.add (K.mul (K.add K.one K.one) (K.mul (K.add ν ν) (K.mul (K.add ν ν) Bp))) (K.add (K.add (K.add (K.add (K.mul (K.mul (K.add K.one K.one) (K.add ν ν)) d1) (K.mul (K.mul (K.mul (K.add K.one K.one) (K.add ν ν)) (K.mul (K.mul h c) Cu)) d2))
        (K.mul (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.mul (K.mul h c) Cu)) d3)) (K.mul (K.mul (K.mul (K.add ν ν) h) Cu) d4)) (K.mul (K.add ν ν) d5))) (K.add (K.add (K.add (K.add (K.mul (K.mul (K.add K.one K.one) (K.add ν ν)) (K.add (K.mul (K.add ν ν) Ba) (K.mul (K.mul h c) (K.mul Cu Bu))))
        (K.mul (K.mul (K.mul (K.add K.one K.one) (K.add ν ν)) (K.mul (K.mul h c) Cu)) (K.add (K.mul (K.add K.one K.one) Bb) (K.mul (K.add K.one K.one) Ba))))
        (K.mul (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.mul (K.mul h c) Cu)) (K.mul (K.add K.one K.one) (K.mul (K.add ν ν) Ba))))
        (K.mul (K.mul (K.mul (K.add ν ν) h) Cu) (K.mul ν ν)))
        (K.mul (K.add ν ν) (K.add (K.mul (K.add K.one K.one) (K.mul (K.mul h (K.mul ν ν)) Cp)) (K.mul (K.add K.one K.one) η))))) (K.neg (K.add (K.add (K.add (K.add (K.mul (K.mul (K.add K.one K.one) (K.add ν ν)) (K.add (K.mul (K.add ν ν) Ba) (K.mul (K.mul h c) (K.mul Cu Bu))))
        (K.mul (K.mul (K.mul (K.add K.one K.one) (K.add ν ν)) (K.mul (K.mul h c) Cu)) (K.add (K.mul (K.add K.one K.one) Bb) (K.mul (K.add K.one K.one) Ba))))
        (K.mul (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.mul (K.mul h c) Cu)) (K.mul (K.add K.one K.one) (K.mul (K.add ν ν) Ba))))
        (K.mul (K.mul (K.mul (K.add ν ν) h) Cu) (K.mul ν ν)))
        (K.mul (K.add ν ν) (K.add (K.mul (K.add K.one K.one) (K.mul (K.mul h (K.mul ν ν)) Cp)) (K.mul (K.add K.one K.one) η))))) := by lib_ring
        _ = K.add (K.add (K.mul (K.add K.one K.one) (K.mul (K.add ν ν) (K.add (K.mul (K.add ν ν) Ba) η))) (K.add (K.add (K.add (K.add (K.mul (K.mul (K.add K.one K.one) (K.add ν ν)) (K.add (K.mul (K.add ν ν) Ba) (K.mul (K.mul h c) (K.mul Cu Bu))))
        (K.mul (K.mul (K.mul (K.add K.one K.one) (K.add ν ν)) (K.mul (K.mul h c) Cu)) (K.add (K.mul (K.add K.one K.one) Bb) (K.mul (K.add K.one K.one) Ba))))
        (K.mul (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.mul (K.mul h c) Cu)) (K.mul (K.add K.one K.one) (K.mul (K.add ν ν) Ba))))
        (K.mul (K.mul (K.mul (K.add ν ν) h) Cu) (K.mul ν ν)))
        (K.mul (K.add ν ν) (K.add (K.mul (K.add K.one K.one) (K.mul (K.mul h (K.mul ν ν)) Cp)) (K.mul (K.add K.one K.one) η))))) (K.neg (K.add (K.add (K.add (K.add (K.mul (K.mul (K.add K.one K.one) (K.add ν ν)) (K.add (K.mul (K.add ν ν) Ba) (K.mul (K.mul h c) (K.mul Cu Bu))))
        (K.mul (K.mul (K.mul (K.add K.one K.one) (K.add ν ν)) (K.mul (K.mul h c) Cu)) (K.add (K.mul (K.add K.one K.one) Bb) (K.mul (K.add K.one K.one) Ba))))
        (K.mul (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.mul (K.mul h c) Cu)) (K.mul (K.add K.one K.one) (K.mul (K.add ν ν) Ba))))
        (K.mul (K.mul (K.mul (K.add ν ν) h) Cu) (K.mul ν ν)))
        (K.mul (K.add ν ν) (K.add (K.mul (K.add K.one K.one) (K.mul (K.mul h (K.mul ν ν)) Cp)) (K.mul (K.add K.one K.one) η))))) := by rw [k]
        _ = (K.mul (K.add K.one K.one) (K.mul (K.add ν ν) (K.add (K.mul (K.add ν ν) Ba) η))) := by lib_ring

include mul_inv h10 in
/-- **The H^4 size of the approximate CN step grows by at most eta.** -/
theorem h4_approx_mono' (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1)
    (ι h ν : R) (hh : O.nn h) (hν : O.nn ν) (hν2 : K.add ν ν ≠ K.zero) (a : I → V3 R) (b F : Nat → I → V3 R)
    (hF : ∀ j, Le K O.toCone (lsum K (fun r => K.mul (w3 K kz r) (dot3 K (F j r) (F j r))) l)
      (lsum K (fun r => K.mul (w3 K kz r) (dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (fun q => add3 K (b j q) (a q)) (fun q => add3 K (b j q) (a q)) r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (fun q => add3 K (b j q) (a q)) (fun q => add3 K (b j q) (a q)) r))) l))
    (st : ∀ j r, PlanarCN.StepV K h ν (wt K kz r) (b (j + 1) r) (a r) (F j r))
    (hb0 : Le K O.toCone (K.add (K.mul (K.add ν ν) (lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (b 0 p) (b 0 p))) l))
        (K.mul (K.mul h (K.mul ν ν)) (lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (w3 K kz p)) (dot3 K (add3 K (b 0 p) (a p)) (add3 K (b 0 p) (a p)))) l)))
      (K.mul (K.add K.one K.one) (K.mul (K.add ν ν) (lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (a p) (a p))) l))))
    (hsmall : Le K O.toCone (K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add (K.add K.one K.one) (K.add K.one K.one))))
        (K.mul (K.mul (EnstH4.c4 K) (K.mul ι ι)) (lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (a p) (a p))) l))) (K.mul ν ν))
    (J : Nat) (η : R)
    (hη : Le K O.toCone (K.mul (K.mul h (K.mul ν ν)) (lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (w3 K kz p)) (dot3 K (add3 K (b J p) (a p)) (add3 K (b J p) (a p)))) l))
      (K.add (K.mul (K.add K.one K.one) (K.mul (K.mul h (K.mul ν ν)) (lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (w3 K kz p)) (dot3 K (add3 K (b (J + 1) p) (a p)) (add3 K (b (J + 1) p) (a p)))) l))) (K.mul (K.add K.one K.one) η))) (h2 : K.add K.one K.one ≠ K.zero) :
    Le K O.toCone (K.mul (K.add ν ν) (lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (b (J + 1) p) (b (J + 1) p))) l)) (K.add (K.mul (K.add ν ν) (lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (a p) (a p))) l)) η) :=
  le_of_mul_le K O (K.add ν ν) _ _ (O.nn_add _ _ hν hν) hν2
    (le_of_mul_le K O (K.add K.one K.one) _ _ (O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)) h2
      (h4_approx_mono K O inv mul_inv h10 l kz hd h1 M hM ι h ν hh hν hν2 a b F hF st hb0 hsmall J η hη))

end Gen
end H4ApproxMono

#print axioms H4ApproxMono.h4_approx_mono
#print axioms H4ApproxMono.h4_approx_mono'
