/-
  ns/TruncDefectSumN.lean — G795-C3L-3d-5: ns/TruncDefectSum with hβ, hαg asked only for t < N (bound for n ≤ N),
  via ns/GronSumN. Original note: TruncDefect.trunc_defect with the defect entering through its time sum
  (ns/GronSum.gron_src): Q_n(a − b) ≤ gⁿ·(Q_0(a − b) + Σ_{t<n} h·2D_t), no uniform bound D_t ≤ Dm needed — the
  time-varying defect (TruncBound.err_bound: D_t ≲ ι²A_tZ_t(C₂ + C₁/(R+1)²)) feeds ns/CondClose.
  Lean 4 core plus ns/TruncDefect, ns/GronSum.
-/
import ns.ForcedDiffStep
import ns.GronwallSrc
import ns.GlobalHolder
import ns.TruncDefect
import ns.GronSum
import ns.GronSumN

namespace TruncDefectSumN
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGlobal EnstGalerkin ForceTwoScale ForceBilin EnstDiff
  ForceDiff EnstGronwall LatticeSum EnstLipschitz TruncDefect

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
theorem trunc_defect_sumN (N : Nat) (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (Rc t0 : Nat) (hRM : Rc ≤ M)
    (ι h ν g : R) (hh : O.nn h) (hν : O.nn ν) (hν0 : ν ≠ K.zero) (a b Nb : Nat → I → V3 R)
    (ha : ∀ t r, Step K h ν (wt K kz r) (a (t + 1) r) (a t r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r))
    (hb : ∀ t r, Step K h ν (wt K kz r) (b (t + 1) r) (b t r) (Nb t r))
    (hβ : ∀ t, t < N → Le K O.toCone (betaT K inv ι Rc t0 l kz a t) (K.mul ν ν))
    (hg : Le K O.toCone K.one g) (hαg : ∀ t, t < N → Le K O.toCone (K.add ν (K.mul h (alphaT K inv ι Rc l kz a b t))) (K.mul ν g)):
    ∀ n, n ≤ N → Le K O.toCone (Q K ν h (Zs K l kz (dS K a b)) (As K l kz (dS K a b)) n)
      (K.mul (GoodGron.gprod K (fun _ => g) n) (K.add (Q K ν h (Zs K l kz (dS K a b)) (As K l kz (dS K a b)) 0)
        (sumN K (fun t => K.mul h (K.mul (two K) (Dt K l kz ι b Nb t))) n))) := by
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have n2 : O.nn (two K) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
  have hZn : ∀ (u : Nat → I → V3 R) t, O.nn (Zs K l kz u t) := fun u t =>
    lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (hw r) (dot3_nn K O.toCone _)) l
  have hAn : ∀ (u : Nat → I → V3 R) t, O.nn (As K l kz u t) := fun u t =>
    lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (O.nn_sq _) (dot3_nn K O.toCone _)) l
  have hiv : O.nn (iv K inv (Rc + 1)) := iv_nn K O inv mul_inv h10 Rc
  have nC1 : O.nn (C1 K inv Rc) := O.nn_add _ _ (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) (RatModel.nn_one' K O.toCone))
    (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) hiv)
  have hα : ∀ t, O.nn (alphaT K inv ι Rc l kz a b t) := fun t => O.nn_mul _ _ n2 (O.nn_add _ _
    (O.nn_mul _ _ n2 (O.nn_mul _ _ (O.nn_mul _ _ n2 (O.nn_sq ι)) (O.nn_mul _ _ nC1 (hZn a t))))
    (O.nn_mul _ _ n2 (O.nn_mul _ _ (O.nn_sq ι) (O.nn_mul _ _ (RatModel.nn_cast K O.toCone 135) (hAn b t)))))
  have hN : ∀ t, Le K O.toCone
      (lsum K (fun r => dot3 K (sub3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r) (Nb t r))
        (sub3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r) (Nb t r))) l)
      (K.add (K.mul (two K) (lsum K (fun r => dot3 K (sub3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)
          (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (b t) (b t) r))
        (sub3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)
          (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (b t) (b t) r))) l)) (K.mul (two K) (Dt K l kz ι b Nb t))) :=
    fun t => GlobalHolder.tri_sq K O l (fun r => Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)
      (fun r => Nl K l (TriadSparse.delta K kz) ι (kv K kz) (b t) (b t) r) (Nb t)
  have hDn : ∀ t, O.nn (Dt K l kz ι b Nb t) := fun t =>
    lsum_nn K O.toCone _ (fun r => dot3_nn K O.toCone _) l
  exact GronSumN.gron_srcN K O ν h (fun _ => g) _ _ (alphaT K inv ι Rc l kz a b)
    (betaT K inv ι Rc t0 l kz a) (fun t => K.mul (two K) (Dt K l kz ι b Nb t)) N hν hν0 hh (hZn _) (hAn _)
    (fun t _ => hα t) hβ (fun _ _ => hg) hαg (fun t _ => O.nn_mul _ _ n2 (hDn t))
    (fun s _ => ForcedDiffStep.forced_step K O inv mul_inv h10 l kz hd h1 M hM Rc t0 hRM ι h ν hh hν a b
      (fun t r => Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r) Nb (Dt K l kz ι b Nb) hN ha hb s)

end Gen
end TruncDefectSumN

#print axioms TruncDefectSumN.trunc_defect_sumN
