/-
  ns/TruncDefect.lean — T37 cycle 1768 (goal G852g, piece c): a coarse Galerkin scheme a (forces Nl(a_t)) against any
  scheme b on the same modes whose forces N^b_t miss the Galerkin nonlinearity by D_t = Σ_r |Nl(b_t)_r − N^b_t r|²
  (b = the low-mode part of a finer truncation; D_t is its truncation error, TruncBound.err_bound). With the doubled
  EnstLipschitz rates α_t, β_t of ForcedDiffStep, β_t ≤ ν², ν + hα_t ≤ νg, 1 ≤ g and D_t ≤ Dm:
      Q_n(a − b) ≤ gⁿ·(Q_0(a − b) + n·h·2Dm)
  — the error between truncations is controlled by the truncation defect alone (a Cauchy estimate in the truncation
  once Dm → 0). Lean 4 core plus ns/ForcedDiffStep, ns/GronwallSrc, ns/GlobalHolder (tri_sq).
-/
import ns.ForcedDiffStep
import ns.GronwallSrc
import ns.GlobalHolder

namespace TruncDefect
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGlobal EnstGalerkin ForceTwoScale ForceBilin EnstDiff
  ForceDiff EnstGronwall LatticeSum EnstLipschitz

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

def Dt (l : List I) (kz : I → Mode) (ι : R) (b Nb : Nat → I → V3 R) (t : Nat) : R :=
  lsum K (fun r => dot3 K (EnstDiff.sub3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (b t) (b t) r) (Nb t r))
    (EnstDiff.sub3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (b t) (b t) r) (Nb t r))) l

def alphaT (ι : R) (Rc : Nat) (l : List I) (kz : I → Mode) (a b : Nat → I → V3 R) (t : Nat) : R :=
  K.mul (two K) (K.add (K.mul (two K) (K.mul (K.mul (two K) (K.mul ι ι)) (K.mul (C1 K inv Rc) (Zs K l kz a t))))
    (K.mul (two K) (K.mul (K.mul ι ι) (K.mul (castN K 135) (As K l kz b t)))))

def betaT (ι : R) (Rc t0 : Nat) (l : List I) (kz : I → Mode) (a : Nat → I → V3 R) (t : Nat) : R :=
  K.mul (two K) (K.mul (two K) (K.mul (K.mul (two K) (K.mul ι ι)) (K.mul (C2 K inv Rc t0) (Zs K l kz a t))))

include mul_inv h10 in
theorem trunc_defect (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (Rc t0 : Nat) (hRM : Rc ≤ M)
    (ι h ν g Dm : R) (hh : O.nn h) (hν : O.nn ν) (hν0 : ν ≠ K.zero) (a b Nb : Nat → I → V3 R)
    (ha : ∀ t r, Step K h ν (wt K kz r) (a (t + 1) r) (a t r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r))
    (hb : ∀ t r, Step K h ν (wt K kz r) (b (t + 1) r) (b t r) (Nb t r))
    (hβ : ∀ t, Le K O.toCone (betaT K inv ι Rc t0 l kz a t) (K.mul ν ν))
    (hg : Le K O.toCone K.one g) (hαg : ∀ t, Le K O.toCone (K.add ν (K.mul h (alphaT K inv ι Rc l kz a b t))) (K.mul ν g))
    (hD : ∀ t, Le K O.toCone (Dt K l kz ι b Nb t) Dm) (hDm : O.nn Dm) :
    ∀ n, Le K O.toCone (Q K ν h (Zs K l kz (dS K a b)) (As K l kz (dS K a b)) n)
      (K.mul (pwr K g n) (K.add (Q K ν h (Zs K l kz (dS K a b)) (As K l kz (dS K a b)) 0)
        (K.mul (castN K n) (K.mul h (K.mul (two K) Dm))))) := by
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
  exact GronwallSrc.gronwall_src K O ν h g (K.mul (two K) Dm) _ _ (alphaT K inv ι Rc l kz a b)
    (betaT K inv ι Rc t0 l kz a) (fun t => K.mul (two K) (Dt K l kz ι b Nb t)) hν hν0 hh (hZn _) (hAn _) hα hβ hg hαg
    (fun t => le_mul_nn K O.toCone (two K) _ _ n2 (hD t)) (O.nn_mul _ _ n2 hDm)
    (fun s => ForcedDiffStep.forced_step K O inv mul_inv h10 l kz hd h1 M hM Rc t0 hRM ι h ν hh hν a b
      (fun t r => Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r) Nb (Dt K l kz ι b Nb) hN ha hb s)

end Gen
end TruncDefect

#print axioms TruncDefect.trunc_defect
