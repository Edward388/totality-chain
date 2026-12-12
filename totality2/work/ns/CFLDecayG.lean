/-
  ns/CFLDecayG.lean — T37 cycle 1313 (goal G787 — done): exponential energy decay for arbitrary data and fixed
  truncation |k|_∞ ≤ M + 1, over an ordered field. Under the hypotheses of CFLGlobal.cfl_global (Leray-projected,
  energy-neutral force, CFL condition β ≤ hν, E_0 + β·Z_0 ≤ E*), with V_n = E_n + β·Z_n:
    wt_ge_one        1 ≤ |k|²  for every integer mode with |k|_∞ ≥ 1
    poincare         Σ|a_r|² ≤ Σ w_r|a_r|²            (discrete Poincaré on mean-zero modes)
    cfl_decay_global (1 + β + hν)ⁿ·V_n ≤ (1 + β)ⁿ·V_0,
  so every discrete run decays geometrically at the rate (1 + β)/(1 + β + hν) per step — no smallness of the data.

  Lean 4 core plus ns/CFLGlobal, ns/CFLDecay, ns/NormCompare, ns/RatModel.
-/
import ns.CFLGlobal
import ns.CFLDecay

namespace CFLDecayG
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGalerkin CFLStep CFLGlobal CFLDecay

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

theorem wt_ge_one (kz : I → Mode) (r : I) (h1 : 1 ≤ nrm (kz r)) : Le K O.toCone K.one (wt K kz r) := by
  have c1 : castN K 1 = K.one := by show K.add K.one K.zero = K.one; lib_ring
  have hm := RatModel.cast_mono K O.toCone 1 (nrm (kz r)) h1
  have hd := nrm_le_dot K O.toCone (kz r)
  refine le_trans' K O.toCone _ _ _ ?_ hd
  cases hm with
  | intro e he =>
    refine ⟨K.add (K.add e e) (K.mul e e), O.nn_add _ _ (O.nn_add _ _ he.1 he.1) (O.nn_sq e), ?_⟩
    rw [← he.2, c1]
    lib_ring

theorem poincare (l : List I) (kz : I → Mode) (h1 : ∀ p, 1 ≤ nrm (kz p)) (a : I → V3 R) :
    Le K O.toCone (lsum K (fun r => dot3 K (a r) (a r)) l) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a r) (a r))) l) := by
  refine lsum_le K O.toCone _ _ (fun r => ?_) l
  have m := le_mul_right' K O.toCone (wt_ge_one K O kz r (h1 r)) (dot3_nn K O.toCone (a r))
  exact le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, by lib_ring⟩ m

include mul_inv h10 in
theorem cfl_decay_global (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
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
    Le K O.toCone
      (K.mul (pw K (K.add (K.add K.one (beta K M ι h ν Es)) (K.mul h ν)) n)
        (K.add (lsum K (fun r => dot3 K (a n r) (a n r)) l)
          (K.mul (beta K M ι h ν Es) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a n r) (a n r))) l))))
      (K.mul (pw K (K.add K.one (beta K M ι h ν Es)) n)
        (K.add (lsum K (fun r => dot3 K (a 0 r) (a 0 r)) l)
          (K.mul (beta K M ι h ν Es) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a 0 r) (a 0 r))) l)))) := by
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have nZ : ∀ t, O.nn (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a t r) (a t r))) l) :=
    fun t => lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (hw r) (dot3_nn K O.toCone _)) l
  have nβ : O.nn (beta K M ι h ν Es) := by
    have three : O.nn (K.add (K.add K.one K.one) K.one) := O.nn_add _ _ (O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)) (RatModel.nn_one' K O.toCone)
    have two : O.nn (K.add K.one K.one) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
    have nc := cM_nn K O M
    exact O.nn_mul _ _ (O.nn_sq h) (O.nn_add _ _ (O.nn_mul _ _ three (O.nn_mul _ _ (O.nn_sq ι) (O.nn_mul _ _ (RatModel.nn_cast K O.toCone 135) (O.nn_mul _ _ (O.nn_sq _) hEs))))
      (O.nn_mul _ _ two (O.nn_mul _ _ (O.nn_sq ν) nc)))
  have hc : O.nn (K.mul h ν) := O.nn_mul _ _ hh hν
  -- E_t ≤ E* for every t (CFLGlobal)
  have hE : ∀ t, Le K O.toCone (lsum K (fun r => dot3 K (a t r) (a t r)) l) Es := by
    intro t
    have g := cfl_global K O inv mul_inv h10 l kz hd h1 M hM ι h ν Es hh hν hEs a N hs hneut hP hcfl h0 t
    have hS : O.nn (sumN K (fun t => lsum K (fun r => K.mul (wt K kz r) (dot3 K (a (t + 1) r) (a (t + 1) r))) l) t) :=
      NSChain.sumN_nn K O.toCone _ (fun k => nZ (k + 1)) t
    refine le_trans' K O.toCone _ _ _ ⟨K.add (K.mul (K.mul h ν) (sumN K (fun t => lsum K (fun r => K.mul (wt K kz r) (dot3 K (a (t + 1) r) (a (t + 1) r))) l) t))
        (K.mul (beta K M ι h ν Es) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a t r) (a t r))) l)),
      O.nn_add _ _ (O.nn_mul _ _ hc hS) (O.nn_mul _ _ nβ (nZ t)), ?_⟩ (le_trans' K O.toCone _ _ _ g h0)
    lib_ring
  exact cfl_decay K O (fun t => lsum K (fun r => dot3 K (a t r) (a t r)) l)
    (fun t => lsum K (fun r => K.mul (wt K kz r) (dot3 K (a t r) (a t r))) l) (K.mul h ν) (beta K M ι h ν Es) nβ hcfl nZ
    (fun t => poincare K O l kz h1 (a t))
    (fun t => cfl_step K O inv mul_inv h10 l kz hd h1 M hM ι h ν Es hh hν (a (t + 1)) (a t) (N t) (hs t) (hneut t) (hP t) (hE t))
    n

end Gen

end CFLDecayG

#print axioms CFLDecayG.wt_ge_one
#print axioms CFLDecayG.poincare
#print axioms CFLDecayG.cfl_decay_global
