/-
  ns/ErrAZ.lean — G795-C3: the defect bound ERR_t of ns/TruncCloseErr (TruncBound.err_bound) has the product form
      ERR_t ≤ κ·A_t·Z_t,   κ = 2(2ι²·C(R′) + 2ι²·C′(R′, t₁)) + 2ι²·135,
  A_t = Σ w²|b_t|², Z_t = Σ w|b_t|² (the high parts are bounded by the full sums: Σ w|hi|² ≤ Σ w²|hi|² ≤ A
  via TruncBound.high_Z and (R_b + 1)² ≥ 1, and Σ w|hi|² ≤ Z). This is the hypothesis D_t ≤ κ·A·Z of ns/TruncClose.
    one_mul_le, alg, err_AZ
  Lean 4 core plus ns/TruncCloseErr.
-/
import ns.TruncCloseErr

namespace ErrAZ
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGlobal EnstGalerkin ForceTwoScale ForceBilin EnstDiff
  ForceDiff EnstGronwall LatticeSum EnstLipschitz TruncDefect TruncError WeightSplit TruncCloseErr

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

theorem one_mul_le (c x : R) (hc : Le K O.toCone K.one c) (hx : O.nn x) : Le K O.toCone x (K.mul c x) := by
  have m := ForceSob.le_mul_right' K O.toCone hc hx
  have e : K.mul K.one x = x := by lib_ring
  rw [e] at m
  exact m

theorem alg (ι A Z Cc Cd c : R) :
    K.add (K.mul (K.add K.one K.one) (K.add (K.mul (K.add K.one K.one) (K.mul (K.mul ι ι) (K.mul A (K.mul Cc Z))))
        (K.mul (K.add K.one K.one) (K.mul (K.mul ι ι) (K.mul A (K.mul Cd Z))))))
      (K.mul (K.add K.one K.one) (K.mul (K.mul ι ι) (K.mul A (K.mul c Z))))
    = K.mul (K.add (K.mul (K.add K.one K.one) (K.add (K.mul (K.add K.one K.one) (K.mul (K.mul ι ι) Cc))
        (K.mul (K.add K.one K.one) (K.mul (K.mul ι ι) Cd))))
      (K.mul (K.add K.one K.one) (K.mul (K.mul ι ι) c))) (K.mul A Z) := by lib_ring

/-- The constant κ. -/
def kap (ι : R) (R' t1 : Nat) : R :=
  K.add (K.mul (K.add K.one K.one) (K.add
      (K.mul (K.add K.one K.one) (K.mul (K.mul ι ι)
        (K.add (K.mul (castN K (cube R')) K.one) (K.mul (castN K 135) (iv K inv (R' + 1))))))
      (K.mul (K.add K.one K.one) (K.mul (K.mul ι ι)
        (K.add (K.mul (castN K (cube R')) (K.mul (inv (castN K (t1 + 1))) (inv (castN K (t1 + 1)))))
          (K.mul (castN K 135) (iv K inv (R' + 1))))))))
    (K.mul (K.add K.one K.one) (K.mul (K.mul ι ι) (castN K 135)))

include mul_inv h10 in
/-- **ERR_t ≤ κ·A_t·Z_t.** -/
theorem err_AZ (l : List I) (kz : I → Mode) (Rb R' t1 : Nat) (ι : R) (b : Nat → I → V3 R) (t : Nat) :
    Le K O.toCone (ERR K inv ι Rb R' t1 l kz b t)
      (K.mul (kap K inv ι R' t1) (K.mul (As K l kz b t) (Zs K l kz b t))) := by
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have n2 : O.nn (K.add K.one K.one) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
  have nι : O.nn (K.mul ι ι) := O.nn_sq ι
  have hA : O.nn (As K l kz b t) :=
    lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (O.nn_mul _ _ (hw r) (hw r)) (dot3_nn K O.toCone _)) l
  have hZ : O.nn (Zs K l kz b t) := lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (hw r) (dot3_nn K O.toCone _)) l
  have hHZn : O.nn (lsum K (fun p => K.mul (wt K kz p) (dot3 K (hiF K (lowB Rb kz) (b t) p) (hiF K (lowB Rb kz) (b t) p))) l) :=
    lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (hw r) (dot3_nn K O.toCone _)) l
  -- high parts ≤ full sums
  have hHA : Le K O.toCone
      (lsum K (fun p => K.mul (K.mul (wt K kz p) (wt K kz p)) (dot3 K (hiF K (lowB Rb kz) (b t) p) (hiF K (lowB Rb kz) (b t) p))) l)
      (As K l kz b t) :=
    lsum_le K O.toCone _ _ (fun p => TruncBound.partH_leW K O (K.mul (wt K kz p) (wt K kz p))
      (O.nn_mul _ _ (hw p) (hw p)) (b t) p (lowB Rb kz p)) l
  have hZZ : Le K O.toCone
      (lsum K (fun p => K.mul (wt K kz p) (dot3 K (hiF K (lowB Rb kz) (b t) p) (hiF K (lowB Rb kz) (b t) p))) l)
      (Zs K l kz b t) :=
    lsum_le K O.toCone _ _ (fun p => TruncBound.partH_leW K O (wt K kz p) (hw p) (b t) p (lowB Rb kz p)) l
  have c1 : Le K O.toCone K.one (castN K (Rb + 1)) := ⟨castN K Rb, RatModel.nn_cast K O.toCone Rb, rfl⟩
  have nc : O.nn (castN K (Rb + 1)) := RatModel.nn_cast K O.toCone (Rb + 1)
  have up : Le K O.toCone
      (lsum K (fun p => K.mul (wt K kz p) (dot3 K (hiF K (lowB Rb kz) (b t) p) (hiF K (lowB Rb kz) (b t) p))) l)
      (K.mul (K.mul (castN K (Rb + 1)) (castN K (Rb + 1)))
        (lsum K (fun p => K.mul (wt K kz p) (dot3 K (hiF K (lowB Rb kz) (b t) p) (hiF K (lowB Rb kz) (b t) p))) l)) := by
    have u1 := one_mul_le K O _ _ c1 hHZn
    have u2 := one_mul_le K O _ _ c1 (O.nn_mul _ _ nc hHZn)
    have e : K.mul (castN K (Rb + 1)) (K.mul (castN K (Rb + 1))
        (lsum K (fun p => K.mul (wt K kz p) (dot3 K (hiF K (lowB Rb kz) (b t) p) (hiF K (lowB Rb kz) (b t) p))) l))
        = K.mul (K.mul (castN K (Rb + 1)) (castN K (Rb + 1)))
        (lsum K (fun p => K.mul (wt K kz p) (dot3 K (hiF K (lowB Rb kz) (b t) p) (hiF K (lowB Rb kz) (b t) p))) l) := by
      generalize castN K (Rb + 1) = c
      generalize lsum K (fun p => K.mul (wt K kz p) (dot3 K (hiF K (lowB Rb kz) (b t) p) (hiF K (lowB Rb kz) (b t) p))) l = x
      lib_ring
    rw [e] at u2
    exact le_trans' K O.toCone _ _ _ u1 u2
  have hZA := le_trans' K O.toCone _ _ _ (le_trans' K O.toCone _ _ _ up (TruncBound.high_Z K O l kz Rb (b t))) hHA
  -- constants
  have hiv : O.nn (iv K inv (R' + 1)) := iv_nn K O inv mul_inv h10 R'
  have hit : O.nn (inv (castN K (t1 + 1))) := iv_nn K O inv mul_inv h10 t1
  have n135 : O.nn (castN K 135) := RatModel.nn_cast K O.toCone 135
  have nCc : O.nn (K.add (K.mul (castN K (cube R')) K.one) (K.mul (castN K 135) (iv K inv (R' + 1)))) :=
    O.nn_add _ _ (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) (RatModel.nn_one' K O.toCone)) (O.nn_mul _ _ n135 hiv)
  have nCd : O.nn (K.add (K.mul (castN K (cube R')) (K.mul (inv (castN K (t1 + 1))) (inv (castN K (t1 + 1)))))
      (K.mul (castN K 135) (iv K inv (R' + 1)))) :=
    O.nn_add _ _ (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) (O.nn_mul _ _ hit hit)) (O.nn_mul _ _ n135 hiv)
  have T1 := le_mul_nn K O.toCone _ _ _ n2 (le_mul_nn K O.toCone _ _ _ nι
    (ForceSob.le_mul_right' K O.toCone hZA (O.nn_mul _ _ nCc hZ)))
  have T2 := le_mul_nn K O.toCone _ _ _ n2 (le_mul_nn K O.toCone _ _ _ nι
    (ForceSob.le_mul_right' K O.toCone hHA (O.nn_mul _ _ nCd hZ)))
  have T3 := le_mul_nn K O.toCone _ _ _ n2 (le_mul_nn K O.toCone _ _ _ nι
    (le_mul_nn K O.toCone _ _ _ hA (le_mul_nn K O.toCone _ _ _ n135 hZZ)))
  have H := le_add' K O.toCone _ _ _ _ (le_mul_nn K O.toCone _ _ _ n2 (le_add' K O.toCone _ _ _ _ T1 T2)) T3
  rw [alg K] at H
  exact H

end Gen
end ErrAZ

#print axioms ErrAZ.one_mul_le
#print axioms ErrAZ.alg
#print axioms ErrAZ.err_AZ
