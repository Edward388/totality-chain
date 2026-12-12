/-
  ns/TruncCloseErrN.lean — G795-C3L-3d-5: ns/TruncCloseErr with hβ, hαg asked only for t < n (ns/TruncDefectSumN).
    trunc_close_wN, trunc_close_errN
  Lean 4 core plus ns/TruncCloseErr, ns/TruncDefectSumN.
-/
import ns.TruncCloseErr
import ns.TruncDefectSumN

namespace TruncCloseErrN
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGlobal EnstGalerkin ForceTwoScale ForceBilin EnstDiff
  ForceDiff EnstGronwall LatticeSum EnstLipschitz TruncDefect TruncError WeightSplit TruncCloseErr

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
theorem trunc_close_wN (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (Rc t0 : Nat) (hRM : Rc ≤ M)
    (ι h ν g : R) (hh : O.nn h) (hν : O.nn ν) (hν0 : ν ≠ K.zero) (a b Nb : Nat → I → V3 R) (n : Nat)
    (ha : ∀ t r, Step K h ν (wt K kz r) (a (t + 1) r) (a t r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r))
    (hb : ∀ t r, Step K h ν (wt K kz r) (b (t + 1) r) (b t r) (Nb t r))
    (hβ : ∀ t, t < n → Le K O.toCone (betaT K inv ι Rc t0 l kz a t) (K.mul ν ν))
    (hg : Le K O.toCone K.one g) (hαg : ∀ t, t < n → Le K O.toCone (K.add ν (K.mul h (alphaT K inv ι Rc l kz a b t))) (K.mul ν g))
    (S : R) (W : Nat → R) (hdef : ∀ t, Le K O.toCone (Dt K l kz ι b Nb t) (W t))
    (hS : Le K O.toCone (sumN K (fun t => K.mul h (W t)) n) S) :
    Le K O.toCone (Q K ν h (Zs K l kz (dS K a b)) (As K l kz (dS K a b)) n)
      (K.mul (GoodGron.gprod K (fun _ => g) n) (K.add (Q K ν h (Zs K l kz (dS K a b)) (As K l kz (dS K a b)) 0)
        (K.mul (two K) S))) := by
  have n2 : O.nn (two K) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
  have A := TruncDefectSumN.trunc_defect_sumN K O inv mul_inv h10 n l kz hd h1 M hM Rc t0 hRM ι h ν g hh hν hν0 a b Nb
    ha hb hβ hg hαg n (Nat.le_refl n)
  have d2 : ∀ t, Le K O.toCone (K.mul (two K) (Dt K l kz ι b Nb t)) (K.mul (two K) (W t)) := fun t =>
    le_mul_nn K O.toCone (two K) _ _ n2 (hdef t)
  have B := le_trans' K O.toCone _ _ _
    (CondClose.sum_scale K O h (two K) _ W hh d2 n) (le_mul_nn K O.toCone _ _ _ n2 hS)
  have hP : O.nn (GoodGron.gprod K (fun _ => g) n) :=
    TruncRate.nn_of_le K O _ _ (RatModel.nn_one' K O.toCone) (GoodGron.one_le_gprod K O (fun _ => g) (fun _ => hg) n)
  have C := le_mul_nn K O.toCone _ _ _ hP
    (le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone (Q K ν h (Zs K l kz (dS K a b)) (As K l kz (dS K a b)) 0)) B)
  exact le_trans' K O.toCone _ _ _ A C

include mul_inv h10 in
/-- **Truncation comparison with the defect bound substituted.** -/
theorem trunc_close_errN (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (Rc t0 : Nat) (hRM : Rc ≤ M)
    (Rb R' t1 : Nat) (hR' : R' ≤ M)
    (ι h ν g : R) (hh : O.nn h) (hν : O.nn ν) (hν0 : ν ≠ K.zero) (a b : Nat → I → V3 R) (n : Nat)
    (ha : ∀ t r, Step K h ν (wt K kz r) (a (t + 1) r) (a t r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r))
    (hb : ∀ t r, Step K h ν (wt K kz r) (b (t + 1) r) (b t r)
      (Nl K (l.filter (lowB Rb kz)) (TriadSparse.delta K kz) ι (kv K kz) (b t) (b t) r))
    (hβ : ∀ t, t < n → Le K O.toCone (betaT K inv ι Rc t0 l kz a t) (K.mul ν ν))
    (hg : Le K O.toCone K.one g) (hαg : ∀ t, t < n → Le K O.toCone (K.add ν (K.mul h (alphaT K inv ι Rc l kz a b t))) (K.mul ν g))
    (S : R) (hS : Le K O.toCone (sumN K (fun t => K.mul h (ERR K inv ι Rb R' t1 l kz b t)) n) S) :
    Le K O.toCone (Q K ν h (Zs K l kz (dS K a b)) (As K l kz (dS K a b)) n)
      (K.mul (GoodGron.gprod K (fun _ => g) n) (K.add (Q K ν h (Zs K l kz (dS K a b)) (As K l kz (dS K a b)) 0)
        (K.mul (two K) S))) :=
  trunc_close_wN K O inv mul_inv h10 l kz hd h1 M hM Rc t0 hRM ι h ν g hh hν hν0 a b
    (fun t r => Nl K (l.filter (lowB Rb kz)) (TriadSparse.delta K kz) ι (kv K kz) (b t) (b t) r) n ha hb hβ hg hαg S
    (ERR K inv ι Rb R' t1 l kz b)
    (fun t => TruncBound.err_bound K O inv mul_inv h10 l kz hd h1 M hM Rb R' t1 hR' ι (b t)) hS

end Gen
end TruncCloseErrN

#print axioms TruncCloseErrN.trunc_close_wN
#print axioms TruncCloseErrN.trunc_close_errN
