/-
  ns/TruncUniformP.lean — T37 (goal G859c2-s3z): ns/TruncUniform for the projected scheme (force Pm r (N_l(A, A)_r), Pm r additive,
  compatible with differences, |Pm r x|² ≤ |x|²): trunc_uniform_P.
  Lean 4 core plus ns/TruncUniform and the projected chain.
-/
import ns.TruncDampSumP
import ns.EnstDiss
import ns.H2Step
import ns.IntForce
import ns.TruncUniform

namespace TruncUniformP
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGlobal EnstGalerkin ForceTwoScale ForceBilin EnstDiff
  ForceDiff TruncError TruncBound RestrStep GronwallSource EnstGronwall WeightSplit LatticeSum TruncCauchy TruncSmall
  TruncStart TruncRate3 TruncStart3 SchemeTele TruncDampSum TruncUniform

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
theorem diss_B_P (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1)
    (ι h ν : R) (hh : O.nn h) (hν : O.nn ν) (hν0 : ν ≠ K.zero) (a : Nat → I → V3 R)
    (Pm : I → V3 R → V3 R) (hne : ∀ r x, Le K O.toCone (dot3 K (Pm r x) (Pm r x)) (dot3 K x x))
    (hs : ∀ t r, Step K h ν (wt K kz r) (a (t + 1) r) (a t r)
      (Pm r (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)))
    (small2 : Le K O.toCone (K.mul (K.add (K.mul (EnstH2.cH K) (K.mul ι ι)) (K.mul (EnstH2.cH K) (K.mul ι ι))) (QH K ν h kz l a 0))
      (K.mul ν (K.mul ν ν))) (n : Nat) :
    Le K O.toCone (K.mul (K.mul h (K.mul ν ν))
        (sumN K (fun t => lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (wt K kz p)) (dot3 K (a t p) (a t p))) l) n))
      (K.mul (K.add K.one K.one) (QH K ν h kz l a 0)) := by
  have two : O.nn (K.add K.one K.one) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
  have three : O.nn (K.add (K.add K.one K.one) K.one) := O.nn_add _ _ two (RatModel.nn_one' K O.toCone)
  have n135 : O.nn (castN K 135) := RatModel.nn_cast K O.toCone 135
  have ncH : O.nn (EnstH2.cH K) := O.nn_add _ _ (O.nn_mul _ _ two (O.nn_mul _ _ three n135)) (O.nn_mul _ _ two n135)
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have e := EnstDiss.enst_diss K O ν h (K.mul (EnstH2.cH K) (K.mul ι ι))
    (fun t => lsum K (fun p => K.mul (K.mul (wt K kz p) (wt K kz p)) (dot3 K (a t p) (a t p))) l)
    (fun t => lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (wt K kz p)) (dot3 K (a t p) (a t p))) l)
    hν hν0 hh (O.nn_mul _ _ ncH (O.nn_sq ι))
    (fun t => lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (O.nn_sq _) (dot3_nn K O.toCone _)) l)
    (fun t => lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (O.nn_mul _ _ (O.nn_sq _) (hw p)) (dot3_nn K O.toCone _)) l)
    (fun t => le_trans' K O.toCone _ _ _
      (H2Step.h2_step K O inv mul_inv h10 l kz hd h1 M hM ι h ν hh hν a
        (fun t r => Pm r (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r))
        (fun t => ForceBound.lsum_le K O.toCone _ _ (fun r => le_mul_nn K O.toCone (wt K kz r) _ _ (dot3_nn K O.toCone _)
          (hne r _)) l) hs t)
      ⟨K.zero, O.nn_zero, by lib_ring⟩) small2 n
  have hQn : O.nn (Q K ν h (fun t => lsum K (fun p => K.mul (K.mul (wt K kz p) (wt K kz p)) (dot3 K (a t p) (a t p))) l)
      (fun t => lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (wt K kz p)) (dot3 K (a t p) (a t p))) l) n) :=
    O.nn_add _ _ (O.nn_mul _ _ hν (lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (O.nn_sq _) (dot3_nn K O.toCone _)) l))
      (O.nn_mul _ _ (O.nn_mul _ _ hh (O.nn_sq ν))
        (lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (O.nn_mul _ _ (O.nn_sq _) (hw p)) (dot3_nn K O.toCone _)) l))
  exact le_trans' K O.toCone _ _ _ ⟨_, O.nn_mul _ _ two hQn, by lib_ring⟩ e

include mul_inv h10 in
theorem trunc_uniform_P (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (Rc R' t0 : Nat) (hRM : R' ≤ M)
    (ι h ν Aa iR : R) (hh : O.nn h) (hν : O.nn ν) (hν0 : ν ≠ K.zero) (hAa : O.nn Aa)
    (hiRn : O.nn iR) (hiR : K.mul (K.mul (castN K (Rc + 1)) (castN K (Rc + 1))) iR = K.one)
    (A B : Nat → I → V3 R)
    (Pm : I → V3 R → V3 R) (hadd : ∀ r x y, Pm r (add3 K x y) = add3 K (Pm r x) (Pm r y))
    (hsub : ∀ r x y, Pm r (sub3 K x y) = sub3 K (Pm r x) (Pm r y))
    (hne : ∀ r x, Le K O.toCone (dot3 K (Pm r x) (Pm r x)) (dot3 K x x))
    (hA : ∀ t r, Step K h ν (wt K kz r) (A (t + 1) r) (A t r) (Pm r (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (A t) (A t) r)))
    (hB : ∀ t r, Step K h ν (wt K kz r) (B (t + 1) r) (B t r)
      (Pm r (Nl K (l.filter (lowB Rc kz)) (TriadSparse.delta K kz) ι (kv K kz) (B t) (B t) r)))
    (hQA : Le K O.toCone (QH K ν h kz l A 0) (K.mul ν Aa))
    (hB0 : B 0 = restr K (lowB Rc kz) (A 0))
    (hsm : Le K O.toCone (K.add (K.add (K.mul (K.mul (two' K) (K.mul (two' K) (two' K))) (K.mul (K.mul ι ι) (K.mul (C1' K inv R') Aa))) (K.mul (K.mul (two' K) (two' K)) (K.mul (K.mul ι ι) (K.mul (castN K 135) Aa))))
      (K.mul (K.mul (two' K) (K.mul (two' K) (two' K))) (K.mul (K.mul ι ι) (K.mul (C2' K inv R' t0) Aa)))) (K.mul ν ν)) (n : Nat)
    (small2 : Le K O.toCone (K.mul (K.add (K.mul (EnstH2.cH K) (K.mul ι ι)) (K.mul (EnstH2.cH K) (K.mul ι ι))) (QH K ν h kz l A 0))
      (K.mul ν (K.mul ν ν))) :
    Le K O.toCone (K.mul (K.mul ν ν) (Q K ν h (fun t => Zl K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A t)) (B t)))
        (fun t => Al K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A t)) (B t))) n))
      (K.mul (K.mul iR (K.mul (two' K) (K.add (K.mul (two' K) (K.add (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul (C1' K inv R') Aa))) (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul (C2' K inv R' t0) Aa))))) (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul Aa (castN K 135))))))) (K.mul (K.add K.one K.one) (QH K ν h kz l A 0))) := by
  have two : O.nn (K.add K.one K.one) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
  have three : O.nn (K.add (K.add K.one K.one) K.one) := O.nn_add _ _ two (RatModel.nn_one' K O.toCone)
  have n135 : O.nn (castN K 135) := RatModel.nn_cast K O.toCone 135
  have ncH : O.nn (EnstH2.cH K) := O.nn_add _ _ (O.nn_mul _ _ two (O.nn_mul _ _ three n135)) (O.nn_mul _ _ two n135)
  have nc : O.nn (K.mul (EnstH2.cH K) (K.mul ι ι)) := O.nn_mul _ _ ncH (O.nn_sq ι)
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have hQ0 : O.nn (QH K ν h kz l A 0) :=
    O.nn_add _ _ (O.nn_mul _ _ hν (lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (O.nn_sq _) (dot3_nn K O.toCone _)) l))
      (O.nn_mul _ _ (O.nn_mul _ _ hh (O.nn_sq ν))
        (lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (O.nn_mul _ _ (O.nn_sq _) (hw p)) (dot3_nn K O.toCone _)) l))
  have smallA : Le K O.toCone (K.mul (K.mul (EnstH2.cH K) (K.mul ι ι)) (QH K ν h kz l A 0)) (K.mul ν (K.mul ν ν)) :=
    le_trans' K O.toCone _ _ _ ⟨K.mul (K.mul (EnstH2.cH K) (K.mul ι ι)) (QH K ν h kz l A 0), O.nn_mul _ _ nc hQ0,
      by lib_ring⟩ small2
  have n2 : O.nn (two' K) := two
  have hiv : O.nn (iv K inv (R' + 1)) := iv_nn K O inv mul_inv h10 R'
  have nC1 : O.nn (C1' K inv R') := O.nn_add _ _ (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) (RatModel.nn_one' K O.toCone))
    (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) hiv)
  have nC2 : O.nn (C2' K inv R' t0) := O.nn_add _ _ (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) (O.nn_sq _))
    (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) hiv)
  have nii : O.nn (K.mul ι ι) := O.nn_sq ι
  have nkap : O.nn (K.mul (two' K) (K.add (K.mul (two' K) (K.add (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul (C1' K inv R') Aa))) (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul (C2' K inv R' t0) Aa))))) (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul Aa (castN K 135)))))) :=
    O.nn_mul _ _ n2 (O.nn_add _ _ (O.nn_mul _ _ n2 (O.nn_add _ _ (O.nn_mul _ _ n2 (O.nn_mul _ _ nii (O.nn_mul _ _ nC1 hAa)))
      (O.nn_mul _ _ n2 (O.nn_mul _ _ nii (O.nn_mul _ _ nC2 hAa))))) (O.nn_mul _ _ n2 (O.nn_mul _ _ nii (O.nn_mul _ _ hAa n135))))
  have hS : ∀ t, Le K O.toCone (St K inv kz l R' t0 ι Aa iR A t) (K.mul (K.mul iR (K.mul (two' K) (K.add (K.mul (two' K) (K.add (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul (C1' K inv R') Aa))) (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul (C2' K inv R' t0) Aa))))) (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul Aa (castN K 135))))))) (Bl K kz l (A t))) := by
    intro t
    obtain ⟨d, hdn, hde⟩ := A_le_B K O kz h1 l (A t)
    refine ⟨K.mul (K.mul iR (K.add (K.mul (K.mul (two' K) (K.mul (two' K) (two' K))) (K.mul (K.mul ι ι) (K.mul (C1' K inv R') Aa)))
      (K.mul (K.mul (two' K) (two' K)) (K.mul (K.mul ι ι) (K.mul Aa (castN K 135)))))) d,
      O.nn_mul _ _ (O.nn_mul _ _ hiRn (O.nn_add _ _ (O.nn_mul _ _ (O.nn_mul _ _ n2 (O.nn_mul _ _ n2 n2)) (O.nn_mul _ _ nii (O.nn_mul _ _ nC1 hAa)))
        (O.nn_mul _ _ (O.nn_mul _ _ n2 n2) (O.nn_mul _ _ nii (O.nn_mul _ _ hAa n135))))) hdn, ?_⟩
    unfold St
    rw [← hde]
    generalize Al K kz l (A t) = Av
    generalize castN K 135 = c135
    lib_ring
  have t := TruncDampSumP.trunc_damp_sum_P K O inv mul_inv h10 l kz hd h1 M hM Rc R' t0 hRM ι h ν Aa iR hh hν hν0 hAa hiRn hiR A B Pm hadd hsub hne hA hB smallA hQA hB0 hsm n
  have hs := IntForce.tsum_le K O h hh _ _ hS n
  rw [tsum_hc K h (K.mul iR (K.mul (two' K) (K.add (K.mul (two' K) (K.add (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul (C1' K inv R') Aa))) (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul (C2' K inv R' t0) Aa))))) (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul Aa (castN K 135))))))) (fun t => Bl K kz l (A t)) n] at hs
  have d : Le K O.toCone (K.mul (K.mul h (K.mul ν ν)) (sumN K (fun t => Bl K kz l (A t)) n))
      (K.mul (K.add K.one K.one) (QH K ν h kz l A 0)) := diss_B_P K O inv mul_inv h10 l kz hd h1 M hM ι h ν hh hν hν0 A Pm hne hA small2 n
  have t2 := le_mul_nn K O.toCone (K.mul ν ν) _ _ (O.nn_sq ν) (le_trans' K O.toCone _ _ _ t hs)
  refine le_trans' K O.toCone _ _ _ t2 (le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, ?_⟩
    (le_mul_nn K O.toCone (K.mul iR (K.mul (two' K) (K.add (K.mul (two' K) (K.add (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul (C1' K inv R') Aa))) (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul (C2' K inv R' t0) Aa))))) (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul Aa (castN K 135))))))) _ _ (O.nn_mul _ _ hiRn nkap) d))
  generalize sumN K (fun t => Bl K kz l (A t)) n = X
  generalize castN K 135 = c135
  lib_ring

end Gen

end TruncUniformP

#print axioms TruncUniformP.diss_B_P
#print axioms TruncUniformP.trunc_uniform_P
