/-
  ns/TruncCauchyUptoP.lean — T37 (goal G859c2-s3z): ns/TruncCauchyUpto for the projected scheme (force Pm r (N_l(A, A)_r), Pm r additive,
  compatible with differences, |Pm r x|² ≤ |x|²): trunc_cauchy_upto_P.
  Lean 4 core plus ns/TruncCauchyUpto and the projected chain.
-/
import ns.TruncStepP
import ns.GronwallUpto
import ns.TruncCauchyUpto

namespace TruncCauchyUptoP
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGlobal EnstGalerkin ForceTwoScale ForceBilin EnstDiff
  ForceDiff TruncError TruncBound RestrStep GronwallSource EnstGronwall WeightSplit LatticeSum TruncCauchy TruncCauchyUpto

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
theorem trunc_cauchy_upto_P (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (Rc R' t0 : Nat) (hRM : R' ≤ M)
    (ι h ν α S : R) (hh : O.nn h) (hν : O.nn ν) (hα0 : O.nn α) (hS0 : O.nn S) (A B : Nat → I → V3 R)
    (Pm : I → V3 R → V3 R) (hadd : ∀ r x y, Pm r (add3 K x y) = add3 K (Pm r x) (Pm r y))
    (hsub : ∀ r x y, Pm r (sub3 K x y) = sub3 K (Pm r x) (Pm r y))
    (hne : ∀ r x, Le K O.toCone (dot3 K (Pm r x) (Pm r x)) (dot3 K x x))
    (hA : ∀ t r, Step K h ν (wt K kz r) (A (t + 1) r) (A t r) (Pm r (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (A t) (A t) r)))
    (hB : ∀ t r, r ∈ l.filter (lowB Rc kz) → Step K h ν (wt K kz r) (B (t + 1) r) (B t r)
      (Pm r (Nl K (l.filter (lowB Rc kz)) (TriadSparse.delta K kz) ι (kv K kz) (B t) (B t) r)))
    (n : Nat) (hα : ∀ t, t < n → Le K O.toCone (alph K inv kz (l.filter (lowB Rc kz)) R' ι (restr K (lowB Rc kz) (A t)) (B t)) α)
    (hβ : ∀ t, t < n → Le K O.toCone (bet K inv kz (l.filter (lowB Rc kz)) R' t0 ι (restr K (lowB Rc kz) (A t))) (K.mul ν ν))
    (hS : ∀ t, t < n → Le K O.toCone (K.mul (two' K) (EB K inv kz l Rc R' t0 ι (A t))) S) (T : Nat) (hT : T ≤ n) :
    Le K O.toCone (K.mul (pwr K ν T)
        (Q K ν h (fun t => Zl K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A t)) (B t)))
          (fun t => Al K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A t)) (B t))) T))
      (K.mul (pwr K (K.add ν (K.mul h α)) T)
        (K.add (Q K ν h (fun t => Zl K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A t)) (B t)))
          (fun t => Al K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A t)) (B t))) 0)
          (K.mul (castN K T) (K.mul h S)))) := by
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have hZn : ∀ (L : List I) (u : I → V3 R), O.nn (Zl K kz L u) := fun L u =>
    lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (hw r) (dot3_nn K O.toCone _)) L
  have hAn : ∀ (L : List I) (u : I → V3 R), O.nn (Al K kz L u) := fun L u =>
    lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (O.nn_sq _) (dot3_nn K O.toCone _)) L
  have n2 : O.nn (two' K) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
  have hiv : O.nn (iv K inv (R' + 1)) := iv_nn K O inv mul_inv h10 R'
  have nC1 : O.nn (C1' K inv R') := O.nn_add _ _ (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) (RatModel.nn_one' K O.toCone))
    (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) hiv)
  have nC2 : O.nn (C2' K inv R' t0) := O.nn_add _ _ (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) (O.nn_sq _))
    (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) hiv)
  have hSn : ∀ t, O.nn (K.mul (two' K) (EB K inv kz l Rc R' t0 ι (A t))) := fun t =>
    O.nn_mul _ _ n2 (O.nn_add _ _
      (O.nn_mul _ _ n2 (O.nn_add _ _
        (O.nn_mul _ _ n2 (O.nn_mul _ _ (O.nn_sq ι) (O.nn_mul _ _ (hZn _ _) (O.nn_mul _ _ nC1 (hZn _ _)))))
        (O.nn_mul _ _ n2 (O.nn_mul _ _ (O.nn_sq ι) (O.nn_mul _ _ (hAn _ _) (O.nn_mul _ _ nC2 (hZn _ _)))))))
      (O.nn_mul _ _ n2 (O.nn_mul _ _ (O.nn_sq ι) (O.nn_mul _ _ (hAn _ _) (O.nn_mul _ _ (RatModel.nn_cast K O.toCone 135) (hZn _ _))))))
  refine GronwallUpto.gronwall_upto K O ν h α S _ _ (fun t => alph K inv kz (l.filter (lowB Rc kz)) R' ι (restr K (lowB Rc kz) (A t)) (B t))
    (fun t => bet K inv kz (l.filter (lowB Rc kz)) R' t0 ι (restr K (lowB Rc kz) (A t)))
    (fun t => K.mul (two' K) (EB K inv kz l Rc R' t0 ι (A t))) hν hh hα0 hS0 (fun t => hAn _ _) n
    (fun t _ => O.nn_add _ _ (O.nn_mul _ _ (O.nn_mul _ _ n2 (O.nn_mul _ _ n2 n2)) (O.nn_mul _ _ (O.nn_sq ι) (O.nn_mul _ _ nC1 (hZn _ _))))
      (O.nn_mul _ _ (O.nn_mul _ _ n2 n2) (O.nn_mul _ _ (O.nn_sq ι) (O.nn_mul _ _ (RatModel.nn_cast K O.toCone 135) (hAn _ _)))))
    hα (fun t _ => hSn t)
    hS hβ (fun t => hZn _ _) ?_ T hT
  intro s _
  exact TruncStepP.trunc_step_P K O inv mul_inv h10 l kz hd h1 M hM Rc R' t0 hRM ι h ν hh hν A B Pm hadd hsub hne hA hB s

end Gen

end TruncCauchyUptoP

#print axioms TruncCauchyUptoP.trunc_cauchy_upto_P
