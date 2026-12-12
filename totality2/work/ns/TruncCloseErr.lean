/-
  ns/TruncCloseErr.lean — G795-C3: the truncation comparison with the defect bound of ns/TruncBound substituted.
  Run a is the full Galerkin run on the mode list l, run b uses the truncated nonlinearity (modes with lowB Rb);
  TruncBound.err_bound bounds the defect D_t by ERR_t (two products ι²·(high part)·(enstrophy) and
  ι²·(weighted mass)·(high enstrophy), constants C(R′), 135/(R′+1)), so
      Q_n(a − b) ≤ gⁿ·(Q_0(a − b) + 2·S),    Σ_{t<n} h·ERR_t ≤ S.
    trunc_close_w     D_t ≤ W_t, Σ h·W_t ≤ S  ⇒  Q_n ≤ gⁿ(Q_0 + 2S)
    trunc_close_err   W_t = ERR_t (TruncBound.err_bound)
  Lean 4 core plus ns/TruncDefectSum, ns/TruncBound, ns/CondClose.
-/
import ns.TruncDefectSum
import ns.TruncBound
import ns.CondClose

namespace TruncCloseErr
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGlobal EnstGalerkin ForceTwoScale ForceBilin EnstDiff
  ForceDiff EnstGronwall LatticeSum EnstLipschitz TruncDefect TruncError WeightSplit

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
theorem trunc_close_w (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (Rc t0 : Nat) (hRM : Rc ≤ M)
    (ι h ν g : R) (hh : O.nn h) (hν : O.nn ν) (hν0 : ν ≠ K.zero) (a b Nb : Nat → I → V3 R)
    (ha : ∀ t r, Step K h ν (wt K kz r) (a (t + 1) r) (a t r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r))
    (hb : ∀ t r, Step K h ν (wt K kz r) (b (t + 1) r) (b t r) (Nb t r))
    (hβ : ∀ t, Le K O.toCone (betaT K inv ι Rc t0 l kz a t) (K.mul ν ν))
    (hg : Le K O.toCone K.one g) (hαg : ∀ t, Le K O.toCone (K.add ν (K.mul h (alphaT K inv ι Rc l kz a b t))) (K.mul ν g))
    (S : R) (W : Nat → R) (hdef : ∀ t, Le K O.toCone (Dt K l kz ι b Nb t) (W t))
    (n : Nat) (hS : Le K O.toCone (sumN K (fun t => K.mul h (W t)) n) S) :
    Le K O.toCone (Q K ν h (Zs K l kz (dS K a b)) (As K l kz (dS K a b)) n)
      (K.mul (GoodGron.gprod K (fun _ => g) n) (K.add (Q K ν h (Zs K l kz (dS K a b)) (As K l kz (dS K a b)) 0)
        (K.mul (two K) S))) := by
  have n2 : O.nn (two K) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
  have A := TruncDefectSum.trunc_defect_sum K O inv mul_inv h10 l kz hd h1 M hM Rc t0 hRM ι h ν g hh hν hν0 a b Nb
    ha hb hβ hg hαg n
  have d2 : ∀ t, Le K O.toCone (K.mul (two K) (Dt K l kz ι b Nb t)) (K.mul (two K) (W t)) := fun t =>
    le_mul_nn K O.toCone (two K) _ _ n2 (hdef t)
  have B := le_trans' K O.toCone _ _ _
    (CondClose.sum_scale K O h (two K) _ W hh d2 n) (le_mul_nn K O.toCone _ _ _ n2 hS)
  have hP : O.nn (GoodGron.gprod K (fun _ => g) n) :=
    TruncRate.nn_of_le K O _ _ (RatModel.nn_one' K O.toCone) (GoodGron.one_le_gprod K O (fun _ => g) (fun _ => hg) n)
  have C := le_mul_nn K O.toCone _ _ _ hP
    (le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone (Q K ν h (Zs K l kz (dS K a b)) (As K l kz (dS K a b)) 0)) B)
  exact le_trans' K O.toCone _ _ _ A C

/-- The defect bound of TruncBound.err_bound at time t for run b (filter cutoff Rb, constants at R′, t0). -/
def ERR (ι : R) (Rb R' t0 : Nat) (l : List I) (kz : I → Mode) (b : Nat → I → V3 R) (t : Nat) : R :=
  (K.add
    (K.mul (K.add K.one K.one) (K.add
      (K.mul (K.add K.one K.one) (K.mul (K.mul ι ι) (K.mul (lsum K (fun p => K.mul (wt K kz p) (dot3 K (hiF K (lowB Rb kz) (b t) p) (hiF K (lowB Rb kz) (b t) p))) l)
        (K.mul (K.add (K.mul (castN K (cube R')) K.one) (K.mul (castN K 135) (iv K inv (R' + 1))))
          (lsum K (fun q => K.mul (wt K kz q) (dot3 K (b t q) (b t q))) l)))))
      (K.mul (K.add K.one K.one) (K.mul (K.mul ι ι) (K.mul (lsum K (fun p => K.mul (K.mul (wt K kz p) (wt K kz p)) (dot3 K (hiF K (lowB Rb kz) (b t) p) (hiF K (lowB Rb kz) (b t) p))) l)
        (K.mul (K.add (K.mul (castN K (cube R')) (K.mul (inv (castN K (t0 + 1))) (inv (castN K (t0 + 1)))))
            (K.mul (castN K 135) (iv K inv (R' + 1))))
          (lsum K (fun q => K.mul (wt K kz q) (dot3 K (b t q) (b t q))) l)))))))
    (K.mul (K.add K.one K.one) (K.mul (K.mul ι ι) (K.mul (lsum K (fun p => K.mul (K.mul (wt K kz p) (wt K kz p)) (dot3 K (b t p) (b t p))) l)
      (K.mul (castN K 135) (lsum K (fun q => K.mul (wt K kz q) (dot3 K (hiF K (lowB Rb kz) (b t) q) (hiF K (lowB Rb kz) (b t) q))) l))))))

include mul_inv h10 in
/-- **Truncation comparison with the defect bound substituted.** -/
theorem trunc_close_err (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (Rc t0 : Nat) (hRM : Rc ≤ M)
    (Rb R' t1 : Nat) (hR' : R' ≤ M)
    (ι h ν g : R) (hh : O.nn h) (hν : O.nn ν) (hν0 : ν ≠ K.zero) (a b : Nat → I → V3 R)
    (ha : ∀ t r, Step K h ν (wt K kz r) (a (t + 1) r) (a t r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r))
    (hb : ∀ t r, Step K h ν (wt K kz r) (b (t + 1) r) (b t r)
      (Nl K (l.filter (lowB Rb kz)) (TriadSparse.delta K kz) ι (kv K kz) (b t) (b t) r))
    (hβ : ∀ t, Le K O.toCone (betaT K inv ι Rc t0 l kz a t) (K.mul ν ν))
    (hg : Le K O.toCone K.one g) (hαg : ∀ t, Le K O.toCone (K.add ν (K.mul h (alphaT K inv ι Rc l kz a b t))) (K.mul ν g))
    (S : R) (n : Nat) (hS : Le K O.toCone (sumN K (fun t => K.mul h (ERR K inv ι Rb R' t1 l kz b t)) n) S) :
    Le K O.toCone (Q K ν h (Zs K l kz (dS K a b)) (As K l kz (dS K a b)) n)
      (K.mul (GoodGron.gprod K (fun _ => g) n) (K.add (Q K ν h (Zs K l kz (dS K a b)) (As K l kz (dS K a b)) 0)
        (K.mul (two K) S))) :=
  trunc_close_w K O inv mul_inv h10 l kz hd h1 M hM Rc t0 hRM ι h ν g hh hν hν0 a b
    (fun t r => Nl K (l.filter (lowB Rb kz)) (TriadSparse.delta K kz) ι (kv K kz) (b t) (b t) r) ha hb hβ hg hαg S
    (ERR K inv ι Rb R' t1 l kz b)
    (fun t => TruncBound.err_bound K O inv mul_inv h10 l kz hd h1 M hM Rb R' t1 hR' ι (b t)) n hS

end Gen
end TruncCloseErr

#print axioms TruncCloseErr.trunc_close_w
#print axioms TruncCloseErr.trunc_close_err
