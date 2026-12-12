/-
  ns/TruncRateUptoP.lean — T37 (goal G859c2-s3z): ns/TruncRateUpto for the projected scheme (force Pm r (N_l(A, A)_r), Pm r additive,
  compatible with differences, |Pm r x|² ≤ |x|²): trunc_rate_upto_P.
  Lean 4 core plus ns/TruncRateUpto and the projected chain.
-/
import ns.TruncRate
import ns.TruncCauchyUptoP
import ns.TruncRateUpto

namespace TruncRateUptoP
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGlobal EnstGalerkin ForceTwoScale ForceBilin EnstDiff
  ForceDiff TruncError TruncBound RestrStep GronwallSource EnstGronwall WeightSplit LatticeSum TruncCauchy TruncRate TruncRateUpto

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
theorem trunc_rate_upto_P (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (Rc R' t0 : Nat) (hRM : R' ≤ M)
    (ι h ν Zb Aa Ab iR : R) (hh : O.nn h) (hν : O.nn ν) (hZb : O.nn Zb) (hAa : O.nn Aa) (hAb : O.nn Ab) (hiRn : O.nn iR)
    (hiR : K.mul (K.mul (castN K (Rc + 1)) (castN K (Rc + 1))) iR = K.one)
    (A B : Nat → I → V3 R)
    (Pm : I → V3 R → V3 R) (hadd : ∀ r x y, Pm r (add3 K x y) = add3 K (Pm r x) (Pm r y))
    (hsub : ∀ r x y, Pm r (sub3 K x y) = sub3 K (Pm r x) (Pm r y))
    (hne : ∀ r x, Le K O.toCone (dot3 K (Pm r x) (Pm r x)) (dot3 K x x))
    (hA : ∀ t r, Step K h ν (wt K kz r) (A (t + 1) r) (A t r) (Pm r (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (A t) (A t) r)))
    (hB : ∀ t r, r ∈ l.filter (lowB Rc kz) → Step K h ν (wt K kz r) (B (t + 1) r) (B t r)
      (Pm r (Nl K (l.filter (lowB Rc kz)) (TriadSparse.delta K kz) ι (kv K kz) (B t) (B t) r)))
    (n : Nat) (hZA : ∀ t, t < n → Le K O.toCone (Zl K kz l (A t)) Zb) (hAA : ∀ t, t < n → Le K O.toCone (Al K kz l (A t)) Aa)
    (hAB : ∀ t, t < n → Le K O.toCone (Al K kz (l.filter (lowB Rc kz)) (B t)) Ab)
    (hβc : Le K O.toCone (K.mul (K.mul (two' K) (K.mul (two' K) (two' K))) (K.mul (K.mul ι ι) (K.mul (C2' K inv R' t0) Zb)))
      (K.mul ν ν)) (T : Nat) (hT : T ≤ n) :
    Le K O.toCone (K.mul (pwr K ν T)
        (Q K ν h (fun t => Zl K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A t)) (B t)))
          (fun t => Al K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A t)) (B t))) T))
      (K.mul (pwr K (K.add ν (K.mul h
          (K.add (K.mul (K.mul (two' K) (K.mul (two' K) (two' K))) (K.mul (K.mul ι ι) (K.mul (C1' K inv R') Zb)))
            (K.mul (K.mul (two' K) (two' K)) (K.mul (K.mul ι ι) (K.mul (castN K 135) Ab)))))) T)
        (K.add (Q K ν h (fun t => Zl K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A t)) (B t)))
          (fun t => Al K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A t)) (B t))) 0)
          (K.mul (castN K T) (K.mul h (K.mul (two' K)
            (K.add
              (K.mul (two' K) (K.add
                (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul (K.mul Aa iR) (K.mul (C1' K inv R') Zb))))
                (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul Aa (K.mul (C2' K inv R' t0) Zb))))))
              (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul Aa (K.mul (castN K 135) (K.mul Aa iR))))))))))) := by
  have n2 : O.nn (two' K) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
  have hiv : O.nn (iv K inv (R' + 1)) := iv_nn K O inv mul_inv h10 R'
  have nC1 : O.nn (C1' K inv R') := O.nn_add _ _ (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) (RatModel.nn_one' K O.toCone))
    (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) hiv)
  have nC2 : O.nn (C2' K inv R' t0) := O.nn_add _ _ (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) (O.nn_sq _))
    (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) hiv)
  have n135 : O.nn (castN K 135) := RatModel.nn_cast K O.toCone 135
  have nii : O.nn (K.mul ι ι) := O.nn_sq ι
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have hZn : ∀ (L : List I) (u : I → V3 R), O.nn (Zl K kz L u) := fun L u =>
    lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (hw r) (dot3_nn K O.toCone _)) L
  have hAn : ∀ (L : List I) (u : I → V3 R), O.nn (Al K kz L u) := fun L u =>
    lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (O.nn_sq _) (dot3_nn K O.toCone _)) L
  have refl := fun (x : R) => le_refl' K O.toCone x
  have hZa : ∀ t, t < n → Le K O.toCone (Zl K kz (l.filter (lowB Rc kz)) (restr K (lowB Rc kz) (A t))) Zb := fun t ht =>
    le_trans' K O.toCone _ _ _ (Z_restr_le K O l kz (lowB Rc kz) (A t)) (hZA t ht)
  have hZh : ∀ t, t < n → Le K O.toCone (Zl K kz l (hiF K (lowB Rc kz) (A t))) (K.mul Aa iR) := fun t ht =>
    Zh_le K O l kz Rc (A t) Aa (hAA t ht) iR hiR hiRn
  have hAh : ∀ t, t < n → Le K O.toCone (Al K kz l (hiF K (lowB Rc kz) (A t))) Aa := fun t ht =>
    le_trans' K O.toCone _ _ _ (lsum_le K O.toCone _ _ (fun p => partH_leW K O (K.mul (wt K kz p) (wt K kz p)) (O.nn_sq _) (A t) p (lowB Rc kz p)) l) (hAA t ht)
  have nZh : O.nn (K.mul Aa iR) := O.nn_mul _ _ hAa hiRn
  refine TruncCauchyUptoP.trunc_cauchy_upto_P K O inv mul_inv h10 l kz hd h1 M hM Rc R' t0 hRM ι h ν _ _ hh hν
    (O.nn_add _ _ (O.nn_mul _ _ (O.nn_mul _ _ n2 (O.nn_mul _ _ n2 n2)) (O.nn_mul _ _ nii (O.nn_mul _ _ nC1 hZb)))
      (O.nn_mul _ _ (O.nn_mul _ _ n2 n2) (O.nn_mul _ _ nii (O.nn_mul _ _ n135 hAb))))
    (O.nn_mul _ _ n2 (O.nn_add _ _ (O.nn_mul _ _ n2 (O.nn_add _ _
        (O.nn_mul _ _ n2 (O.nn_mul _ _ nii (O.nn_mul _ _ nZh (O.nn_mul _ _ nC1 hZb))))
        (O.nn_mul _ _ n2 (O.nn_mul _ _ nii (O.nn_mul _ _ hAa (O.nn_mul _ _ nC2 hZb))))))
      (O.nn_mul _ _ n2 (O.nn_mul _ _ nii (O.nn_mul _ _ hAa (O.nn_mul _ _ n135 nZh))))))
    A B Pm hadd hsub hne hA hB n ?_ ?_ ?_ T hT
  · intro t ht
    exact le_add' K O.toCone _ _ _ _
      (le_mul_nn K O.toCone _ _ _ (O.nn_mul _ _ n2 (O.nn_mul _ _ n2 n2)) (le_mul_nn K O.toCone _ _ _ nii
        (le_mul_nn K O.toCone _ _ _ nC1 (hZa t ht))))
      (le_mul_nn K O.toCone _ _ _ (O.nn_mul _ _ n2 n2) (le_mul_nn K O.toCone _ _ _ nii
        (le_mul_nn K O.toCone _ _ _ n135 (hAB t ht))))
  · intro t ht
    exact le_trans' K O.toCone _ _ _ (le_mul_nn K O.toCone _ _ _ (O.nn_mul _ _ n2 (O.nn_mul _ _ n2 n2))
      (le_mul_nn K O.toCone _ _ _ nii (le_mul_nn K O.toCone _ _ _ nC2 (hZa t ht)))) hβc
  · intro t ht
    refine le_mul_nn K O.toCone _ _ _ n2 (le_add' K O.toCone _ _ _ _
      (le_mul_nn K O.toCone _ _ _ n2 (le_add' K O.toCone _ _ _ _
        (le_mul_nn K O.toCone _ _ _ n2 (le_mul_nn K O.toCone _ _ _ nii
          (mm K O _ _ _ _ (hZn _ _) (O.nn_mul _ _ nC1 hZb) (hZh t ht) (le_mul_nn K O.toCone _ _ _ nC1 (hZA t ht)))))
        (le_mul_nn K O.toCone _ _ _ n2 (le_mul_nn K O.toCone _ _ _ nii
          (mm K O _ _ _ _ (hAn _ _) (O.nn_mul _ _ nC2 hZb) (hAh t ht) (le_mul_nn K O.toCone _ _ _ nC2 (hZA t ht)))))))
      (le_mul_nn K O.toCone _ _ _ n2 (le_mul_nn K O.toCone _ _ _ nii
        (mm K O _ _ _ _ (hAn _ _) (O.nn_mul _ _ n135 nZh) (hAA t ht) (le_mul_nn K O.toCone _ _ _ n135 (hZh t ht))))))

end Gen

end TruncRateUptoP

#print axioms TruncRateUptoP.trunc_rate_upto_P
