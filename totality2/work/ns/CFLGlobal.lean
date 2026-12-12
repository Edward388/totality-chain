/-
  ns/CFLGlobal.lean — T37 cycle 1219 (goal G775 — done): global discrete energy bound for arbitrary data, fixed
  truncation |k|_∞ ≤ M + 1, under a CFL condition, over an ordered field. With E_t = Σ|a_t|², Z_t = Σ w|a_t|²,
  β = h²(3ι²·135·c_M²·E* + 2ν²·c_M), c_M = 3(M+1)²: if the force is energy-neutral and Leray-projected at every step,
  β ≤ hν, and E_0 + β·Z_0 ≤ E*, then for every n
    cfl_global   E_n + hν·Σ_{t<n} Z_{t+1} + β·Z_n ≤ E_0 + β·Z_0
  — the a priori bounds of Leray's weak solutions (L^∞L² and L²H¹) for the truncated implicit scheme, every datum.

  Lean 4 core plus ns/CFLStep, ns/CFLEnergy.
-/
import ns.CFLStep
import ns.CFLEnergy

namespace CFLGlobal
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGalerkin EnstDiff WeightH2 EnergyStep CFLStep CFLEnergy

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

def beta (M : Nat) (ι h ν Es : R) : R :=
  K.mul (K.mul h h) (K.add (K.mul (K.add (K.add K.one K.one) K.one) (K.mul (K.mul ι ι) (K.mul (castN K 135) (K.mul (K.mul (cM K M) (cM K M)) Es))))
    (K.mul (K.add K.one K.one) (K.mul (K.mul ν ν) (cM K M))))

include mul_inv h10 in
theorem cfl_global (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1)
    (ι h ν Es : R) (hh : O.nn h) (hν : O.nn ν) (hEs : O.nn Es) (a N : Nat → I → V3 R)
    (hs : ∀ t r, Step K h ν (wt K kz r) (a (t + 1) r) (a t r) (N t r))
    (hneut : ∀ t, lsum K (fun r => dot3 K (N t r) (a t r)) l = K.zero)
    (hP : ∀ t, Le K O.toCone (lsum K (fun r => dot3 K (N t r) (N t r)) l)
      (lsum K (fun r => dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)) l))
    (hcfl : Le K O.toCone (beta K M ι h ν Es) (K.mul h ν))
    (h0 : Le K O.toCone (K.add (lsum K (fun r => dot3 K (a 0 r) (a 0 r)) l)
      (K.mul (beta K M ι h ν Es) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a 0 r) (a 0 r))) l))) Es) (n : Nat) :
    Le K O.toCone (K.add (K.add (lsum K (fun r => dot3 K (a n r) (a n r)) l)
        (K.mul (K.mul h ν) (sumN K (fun t => lsum K (fun r => K.mul (wt K kz r) (dot3 K (a (t + 1) r) (a (t + 1) r))) l) n)))
        (K.mul (beta K M ι h ν Es) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a n r) (a n r))) l)))
      (K.add (lsum K (fun r => dot3 K (a 0 r) (a 0 r)) l)
        (K.mul (beta K M ι h ν Es) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a 0 r) (a 0 r))) l))) := by
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have nβ : O.nn (beta K M ι h ν Es) := by
    have three : O.nn (K.add (K.add K.one K.one) K.one) := O.nn_add _ _ (O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)) (RatModel.nn_one' K O.toCone)
    have two : O.nn (K.add K.one K.one) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
    have nc := cM_nn K O M
    exact O.nn_mul _ _ (O.nn_sq h) (O.nn_add _ _ (O.nn_mul _ _ three (O.nn_mul _ _ (O.nn_sq ι) (O.nn_mul _ _ (RatModel.nn_cast K O.toCone 135) (O.nn_mul _ _ (O.nn_sq _) hEs))))
      (O.nn_mul _ _ two (O.nn_mul _ _ (O.nn_sq ν) nc)))
  exact cfl_energy K O (fun t => lsum K (fun r => dot3 K (a t r) (a t r)) l)
    (fun t => lsum K (fun r => K.mul (wt K kz r) (dot3 K (a t r) (a t r))) l) (K.mul h ν) (beta K M ι h ν Es) Es nβ hcfl
    (fun t => lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (hw r) (dot3_nn K O.toCone _)) l)
    (fun t hE => cfl_step K O inv mul_inv h10 l kz hd h1 M hM ι h ν Es hh hν (a (t + 1)) (a t) (N t) (hs t) (hneut t) (hP t) hE)
    h0 n

end Gen

end CFLGlobal

#print axioms CFLGlobal.cfl_global
