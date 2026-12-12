/-
  ns/TruncClose.lean — G795-C3: the truncation comparison closed by the A·Z input. Two truncated Crank–Nicolson runs
  (ns/TruncDefectSum): if the defect satisfies D_t ≤ κ·A2_t·Z2_t (the shape of TruncBound.err_bound) and
  Σ_{t<n} h·A2_t·Z2_t ≤ S_AZ, then
      Q_n(a − b) ≤ gⁿ·(Q_0(a − b) + 2κ·S_AZ).
    trunc_close
  Lean 4 core plus ns/TruncDefectSum, ns/CondClose.
-/
import ns.TruncDefectSum
import ns.CondClose

namespace TruncClose
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGlobal EnstGalerkin ForceTwoScale ForceBilin EnstDiff
  ForceDiff EnstGronwall LatticeSum EnstLipschitz TruncDefect

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
theorem trunc_close (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (Rc t0 : Nat) (hRM : Rc ≤ M)
    (ι h ν g : R) (hh : O.nn h) (hν : O.nn ν) (hν0 : ν ≠ K.zero) (a b Nb : Nat → I → V3 R)
    (ha : ∀ t r, Step K h ν (wt K kz r) (a (t + 1) r) (a t r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r))
    (hb : ∀ t r, Step K h ν (wt K kz r) (b (t + 1) r) (b t r) (Nb t r))
    (hβ : ∀ t, Le K O.toCone (betaT K inv ι Rc t0 l kz a t) (K.mul ν ν))
    (hg : Le K O.toCone K.one g) (hαg : ∀ t, Le K O.toCone (K.add ν (K.mul h (alphaT K inv ι Rc l kz a b t))) (K.mul ν g))
    (κ SAZ : R) (A2 Z2 : Nat → R) (hκ : O.nn κ)
    (hdef : ∀ t, Le K O.toCone (Dt K l kz ι b Nb t) (K.mul κ (K.mul (A2 t) (Z2 t))))
    (n : Nat) (hSAZ : Le K O.toCone (sumN K (fun t => K.mul h (K.mul (A2 t) (Z2 t))) n) SAZ) :
    Le K O.toCone (Q K ν h (Zs K l kz (dS K a b)) (As K l kz (dS K a b)) n)
      (K.mul (GoodGron.gprod K (fun _ => g) n) (K.add (Q K ν h (Zs K l kz (dS K a b)) (As K l kz (dS K a b)) 0)
        (K.mul (K.mul (two K) κ) SAZ))) := by
  have n2 : O.nn (two K) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
  have A := TruncDefectSum.trunc_defect_sum K O inv mul_inv h10 l kz hd h1 M hM Rc t0 hRM ι h ν g hh hν hν0 a b Nb
    ha hb hβ hg hαg n
  have d2 : ∀ t, Le K O.toCone (K.mul (two K) (Dt K l kz ι b Nb t))
      (K.mul (K.mul (two K) κ) (K.mul (A2 t) (Z2 t))) := fun t => by
    have m := le_mul_nn K O.toCone (two K) _ _ n2 (hdef t)
    have e : K.mul (two K) (K.mul κ (K.mul (A2 t) (Z2 t))) = K.mul (K.mul (two K) κ) (K.mul (A2 t) (Z2 t)) := by
      generalize K.mul (A2 t) (Z2 t) = w
      generalize two K = c
      lib_ring
    rw [e] at m
    exact m
  have B := le_trans' K O.toCone _ _ _
    (CondClose.sum_scale K O h (K.mul (two K) κ) _ (fun t => K.mul (A2 t) (Z2 t)) hh d2 n)
    (le_mul_nn K O.toCone _ _ _ (O.nn_mul _ _ n2 hκ) hSAZ)
  have hP : O.nn (GoodGron.gprod K (fun _ => g) n) :=
    TruncRate.nn_of_le K O _ _ (RatModel.nn_one' K O.toCone) (GoodGron.one_le_gprod K O (fun _ => g) (fun _ => hg) n)
  have C := le_mul_nn K O.toCone _ _ _ hP
    (le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone (Q K ν h (Zs K l kz (dS K a b)) (As K l kz (dS K a b)) 0)) B)
  exact le_trans' K O.toCone _ _ _ A C

end Gen
end TruncClose

#print axioms TruncClose.trunc_close
