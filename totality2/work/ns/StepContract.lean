/-
  ns/StepContract.lean — T37 cycle 1840 (goal G858a, piece 4b): two k-steps of the scheme from two different states
  contract the enstrophy difference, over an ordered field. For Galerkin solutions u, v on the same modes (forces
  Nl(u), Nl(v)) with the doubled rates of ForcedDiffStep satisfying 2(α_t + β_t) ≤ ν², m = ν + kν²:
    two_step   Q(u − v)(2) ≤ iP·(2ν + kν²)²·Q(u − v)(0)   whenever iP·(2m)² = 1, iP ≥ 0
  (ForcedDiffStep.forced_step with zero defect, DampContract.contr_diss, DampContract.geo with n = 2). With
  u = c_n (k-steps from a_n), v = b_{2n+·} this is the hypothesis y_n ≤ G·x_n of StepUniform.step_uniform,
  G = iP·(2ν + kν²)² < 1.
  Lean 4 core plus ns/LipDamp, ns/DampContract.
-/
import ns.LipDamp
import ns.DampContract

namespace StepContract
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGlobal EnstGalerkin ForceTwoScale ForceBilin EnstDiff
  ForceDiff EnstGronwall LatticeSum EnstLipschitz TruncDefect

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
theorem two_step (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (Rc t0 : Nat) (hRM : Rc ≤ M)
    (ι k ν iP : R) (hk : O.nn k) (hν : O.nn ν) (hiPn : O.nn iP) (hiP : K.mul iP (pwr K (K.mul (K.add K.one K.one) (K.add ν (K.mul k (K.mul ν ν)))) 2) = K.one) (u v : Nat → I → V3 R)
    (hu : ∀ t r, Step K k ν (wt K kz r) (u (t + 1) r) (u t r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (u t) (u t) r))
    (hv : ∀ t r, Step K k ν (wt K kz r) (v (t + 1) r) (v t r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (v t) (v t) r))
    (hab : ∀ t, Le K O.toCone (K.mul (K.add K.one K.one) (K.add (alphaT K inv ι Rc l kz u v t) (betaT K inv ι Rc t0 l kz u t))) (K.mul ν ν)) :
    Le K O.toCone (Q K ν k (Zs K l kz (dS K u v)) (As K l kz (dS K u v)) 2) (K.mul (K.mul iP (pwr K (K.add (K.add ν ν) (K.mul k (K.mul ν ν))) 2)) (Q K ν k (Zs K l kz (dS K u v)) (As K l kz (dS K u v)) 0)) := by
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have n2 : O.nn (two K) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
  have hZn : ∀ (u : Nat → I → V3 R) t, O.nn (Zs K l kz u t) := fun u t =>
    lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (hw r) (dot3_nn K O.toCone _)) l
  have hAn : ∀ (u : Nat → I → V3 R) t, O.nn (As K l kz u t) := fun u t =>
    lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (O.nn_sq _) (dot3_nn K O.toCone _)) l
  have hiv : O.nn (iv K inv (Rc + 1)) := iv_nn K O inv mul_inv h10 Rc
  have nC1 : O.nn (C1 K inv Rc) := O.nn_add _ _ (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) (RatModel.nn_one' K O.toCone))
    (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) hiv)
  have hα : ∀ t, O.nn (alphaT K inv ι Rc l kz u v t) := fun t => O.nn_mul _ _ n2 (O.nn_add _ _
    (O.nn_mul _ _ n2 (O.nn_mul _ _ (O.nn_mul _ _ n2 (O.nn_sq ι)) (O.nn_mul _ _ nC1 (hZn u t))))
    (O.nn_mul _ _ n2 (O.nn_mul _ _ (O.nn_sq ι) (O.nn_mul _ _ (RatModel.nn_cast K O.toCone 135) (hAn v t)))))
  have hN : ∀ t, Le K O.toCone
      (lsum K (fun r => dot3 K (sub3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (u t) (u t) r)
          (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (v t) (v t) r))
        (sub3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (u t) (u t) r)
          (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (v t) (v t) r))) l)
      (K.add (K.mul (two K) (lsum K (fun r => dot3 K (sub3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (u t) (u t) r)
          (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (v t) (v t) r))
        (sub3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (u t) (u t) r)
          (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (v t) (v t) r))) l)) (K.mul (two K) K.zero)) := by
    intro t
    have hX := lsum_nn K O.toCone (fun r => dot3 K (sub3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (u t) (u t) r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (v t) (v t) r)) (sub3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (u t) (u t) r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (v t) (v t) r)))
      (fun r => dot3_nn K O.toCone (sub3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (u t) (u t) r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (v t) (v t) r))) l
    generalize lsum K (fun r => dot3 K (sub3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (u t) (u t) r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (v t) (v t) r)) (sub3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (u t) (u t) r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (v t) (v t) r))) l = X at hX ⊢
    exact ⟨K.add X K.zero, O.nn_add _ _ hX O.nn_zero,
      by show K.add X (K.add X K.zero) = K.add (K.mul (K.add K.one K.one) X) (K.mul (K.add K.one K.one) K.zero); lib_ring⟩
  have st := fun s => ForcedDiffStep.forced_step K O inv mul_inv h10 l kz hd h1 M hM Rc t0 hRM ι k ν hk hν u v
    (fun t r => Nl K l (TriadSparse.delta K kz) ι (kv K kz) (u t) (u t) r) (fun t r => Nl K l (TriadSparse.delta K kz) ι (kv K kz) (v t) (v t) r) (fun _ => K.zero) hN hu hv s
  have hZA : ∀ t, Le K O.toCone (Zs K l kz (dS K u v) t) (As K l kz (dS K u v) t) := fun t =>
    EnstH2.Z_le_A K O kz h1 l (dS K u v t)
  have diss : ∀ t, Le K O.toCone (K.add (K.mul (K.add K.one K.one) (Q K ν k (Zs K l kz (dS K u v)) (As K l kz (dS K u v)) (t + 1))) (K.mul (K.mul k (K.mul ν ν)) (As K l kz (dS K u v) t)))
      (K.mul (K.add K.one K.one) (Q K ν k (Zs K l kz (dS K u v)) (As K l kz (dS K u v)) t)) := fun t =>
    DampContract.contr_diss K O ν k (alphaT K inv ι Rc l kz u v t) (betaT K inv ι Rc t0 l kz u t)
      (Zs K l kz (dS K u v) t) (As K l kz (dS K u v) t) (Zs K l kz (dS K u v) (t + 1)) (As K l kz (dS K u v) (t + 1))
      hk (hα t) (hAn _ t) (hZA t) (hab t)
      (le_trans' K O.toCone _ _ _ (st t) ⟨K.zero, O.nn_zero, by unfold alphaT betaT; unfold two; lib_ring⟩)
  have g := DampContract.geo K O ν k (Zs K l kz (dS K u v)) (As K l kz (dS K u v)) hν hk hZA diss 2
  refine le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, ?_⟩
    (le_trans' K O.toCone _ _ _ (le_mul_nn K O.toCone iP _ _ hiPn g) ⟨K.zero, O.nn_zero, ?_⟩)
  · generalize Q K ν k (Zs K l kz (dS K u v)) (As K l kz (dS K u v)) 2 = Q2
    rw [show K.mul iP (K.mul (pwr K (K.mul (K.add K.one K.one) (K.add ν (K.mul k (K.mul ν ν)))) 2) Q2) = K.mul (K.mul iP (pwr K (K.mul (K.add K.one K.one) (K.add ν (K.mul k (K.mul ν ν)))) 2)) Q2 by lib_ring, hiP]
    lib_ring
  · generalize Q K ν k (Zs K l kz (dS K u v)) (As K l kz (dS K u v)) 0 = Q0
    generalize (pwr K (K.add (K.add ν ν) (K.mul k (K.mul ν ν))) 2) = b2
    lib_ring

end Gen
end StepContract

#print axioms StepContract.two_step
