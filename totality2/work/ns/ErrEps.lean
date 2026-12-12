/-
  ns/ErrEps.lean — G795-C3L-3b: the defect bound with the cutoff gain kept. With H_Z = Σ w|hi b|² (the high part,
  cutoff R_b) and (R_b + 1)²·H_Z ≤ A (TruncBound.high_Z):
      ERR_t ≤ κ₁·A_t·Z_t + κ₃·A_t·H_Z,t,
      κ₁ = 2(2ι²·C(R′)·(R_b + 1)⁻² + 2ι²·C′(R′, t₁)),  κ₃ = 2ι²·135,
  so κ₁ → 0 by choosing R′ (C′ ∋ 135/(R′+1)), then t₁ ≫ R′^{3/2} (C′ ∋ R′³/(t₁+1)²), then R_b ≫ R′^{3/2}; the term
  A·H_Z (low × high interaction) is the remaining open input (high-mode tail of the truncated run).
    HZ, kap1, kap3, err_eps
  Lean 4 core plus ns/ErrAZ.
-/
import ns.ErrAZ

namespace ErrEps
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGlobal EnstGalerkin ForceTwoScale ForceBilin EnstDiff
  ForceDiff EnstGronwall LatticeSum EnstLipschitz TruncDefect TruncError WeightSplit TruncCloseErr ErrAZ

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

/-- The high-mode enstrophy of b_t (cutoff R_b). -/
def HZ (l : List I) (kz : I → Mode) (Rb : Nat) (b : Nat → I → V3 R) (t : Nat) : R :=
  lsum K (fun p => K.mul (wt K kz p) (dot3 K (hiF K (lowB Rb kz) (b t) p) (hiF K (lowB Rb kz) (b t) p))) l

def kap1 (ι : R) (Rb R' t1 : Nat) : R :=
  K.mul (K.add K.one K.one) (K.add
    (K.mul (K.mul (K.add K.one K.one) (K.mul ι ι))
      (K.mul (K.add (K.mul (castN K (cube R')) K.one) (K.mul (castN K 135) (iv K inv (R' + 1))))
        (K.mul (iv K inv (Rb + 1)) (iv K inv (Rb + 1)))))
    (K.mul (K.mul (K.add K.one K.one) (K.mul ι ι))
      (K.add (K.mul (castN K (cube R')) (K.mul (inv (castN K (t1 + 1))) (inv (castN K (t1 + 1)))))
        (K.mul (castN K 135) (iv K inv (R' + 1))))))

def kap3 (ι : R) : R := K.mul (K.mul (K.add K.one K.one) (K.mul ι ι)) (castN K 135)

include mul_inv h10 in
theorem err_eps (l : List I) (kz : I → Mode) (Rb R' t1 : Nat) (ι : R) (b : Nat → I → V3 R) (t : Nat) :
    Le K O.toCone (ERR K inv ι Rb R' t1 l kz b t)
      (K.add (K.mul (kap1 K inv ι Rb R' t1) (K.mul (As K l kz b t) (Zs K l kz b t)))
        (K.mul (kap3 K ι) (K.mul (As K l kz b t) (HZ K l kz Rb b t)))) := by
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
  have hcA := le_trans' K O.toCone _ _ _ (TruncBound.high_Z K O l kz Rb (b t)) hHA
  have hiv2 : O.nn (K.mul (iv K inv (Rb + 1)) (iv K inv (Rb + 1))) := O.nn_sq _
  have m := le_mul_nn K O.toCone _ _ _ hiv2 hcA
  have e : K.mul (K.mul (iv K inv (Rb + 1)) (iv K inv (Rb + 1)))
      (K.mul (K.mul (castN K (Rb + 1)) (castN K (Rb + 1)))
        (lsum K (fun p => K.mul (wt K kz p) (dot3 K (hiF K (lowB Rb kz) (b t) p) (hiF K (lowB Rb kz) (b t) p))) l))
      = K.mul (K.mul (K.mul (castN K (Rb + 1)) (iv K inv (Rb + 1))) (K.mul (castN K (Rb + 1)) (iv K inv (Rb + 1))))
        (lsum K (fun p => K.mul (wt K kz p) (dot3 K (hiF K (lowB Rb kz) (b t) p) (hiF K (lowB Rb kz) (b t) p))) l) := by
    generalize castN K (Rb + 1) = c
    generalize iv K inv (Rb + 1) = v
    generalize lsum K (fun p => K.mul (wt K kz p) (dot3 K (hiF K (lowB Rb kz) (b t) p) (hiF K (lowB Rb kz) (b t) p))) l = x
    lib_ring
  rw [e, iv_mul K O inv mul_inv h10 Rb] at m
  have e2 : K.mul (K.mul K.one K.one)
      (lsum K (fun p => K.mul (wt K kz p) (dot3 K (hiF K (lowB Rb kz) (b t) p) (hiF K (lowB Rb kz) (b t) p))) l)
      = lsum K (fun p => K.mul (wt K kz p) (dot3 K (hiF K (lowB Rb kz) (b t) p) (hiF K (lowB Rb kz) (b t) p))) l := by
    generalize lsum K (fun p => K.mul (wt K kz p) (dot3 K (hiF K (lowB Rb kz) (b t) p) (hiF K (lowB Rb kz) (b t) p))) l = x
    lib_ring
  rw [e2] at m
  have hZA : Le K O.toCone
      (lsum K (fun p => K.mul (wt K kz p) (dot3 K (hiF K (lowB Rb kz) (b t) p) (hiF K (lowB Rb kz) (b t) p))) l)
      (K.mul (K.mul (iv K inv (Rb + 1)) (iv K inv (Rb + 1))) (As K l kz b t)) := m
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
  have T3' : Le K O.toCone
      (K.mul (K.add K.one K.one) (K.mul (K.mul ι ι) (K.mul (As K l kz b t) (K.mul (castN K 135) (HZ K l kz Rb b t)))))
      (K.mul (K.add K.one K.one) (K.mul (K.mul ι ι) (K.mul (As K l kz b t) (K.mul (castN K 135) (HZ K l kz Rb b t))))) :=
    le_refl' K O.toCone _
  have H := le_add' K O.toCone _ _ _ _ (le_mul_nn K O.toCone _ _ _ n2 (le_add' K O.toCone _ _ _ _ T1 T2)) T3'
  refine le_trans' K O.toCone _ _ _ H ⟨K.zero, O.nn_zero, ?_⟩
  show K.add (K.add (K.mul (K.add K.one K.one) (K.add
      (K.mul (K.add K.one K.one) (K.mul (K.mul ι ι) (K.mul (K.mul (K.mul (iv K inv (Rb + 1)) (iv K inv (Rb + 1))) (As K l kz b t))
        (K.mul (K.add (K.mul (castN K (cube R')) K.one) (K.mul (castN K 135) (iv K inv (R' + 1)))) (Zs K l kz b t)))))
      (K.mul (K.add K.one K.one) (K.mul (K.mul ι ι) (K.mul (As K l kz b t)
        (K.mul (K.add (K.mul (castN K (cube R')) (K.mul (inv (castN K (t1 + 1))) (inv (castN K (t1 + 1)))))
          (K.mul (castN K 135) (iv K inv (R' + 1)))) (Zs K l kz b t)))))))
      (K.mul (K.add K.one K.one) (K.mul (K.mul ι ι) (K.mul (As K l kz b t) (K.mul (castN K 135) (HZ K l kz Rb b t)))))) K.zero
    = K.add (K.mul (kap1 K inv ι Rb R' t1) (K.mul (As K l kz b t) (Zs K l kz b t)))
        (K.mul (kap3 K ι) (K.mul (As K l kz b t) (HZ K l kz Rb b t)))
  unfold kap1 kap3
  generalize As K l kz b t = A
  generalize Zs K l kz b t = Z
  generalize HZ K l kz Rb b t = H
  generalize iv K inv (Rb + 1) = v
  generalize iv K inv (R' + 1) = w
  generalize inv (castN K (t1 + 1)) = s
  generalize castN K (cube R') = q
  generalize castN K 135 = f
  lib_ring

end Gen
end ErrEps

#print axioms ErrEps.err_eps
