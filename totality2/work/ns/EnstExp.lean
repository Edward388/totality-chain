/-
  ns/EnstExp.lean — T37 cycle 1337 (goal G796 — done): exponential decay of the enstrophy functional in the
  small-data regime, over an ordered field. With Q_t = νZ_t + hν²A_t, the step Q_{t+1} ≤ νZ_t + h·c·A_t·Z_t,
  2c·Q_0 ≤ ν³ and Z_t ≤ A_t (|k| ≥ 1):
    exp_step    (2 + 2hν)·Q_{t+1} ≤ (2 + hν)·Q_t        (witness hν²(A − Z) + (1 + hν)·s from EnstDiss.diss_step)
    enst_exp    (2 + 2hν)ⁿ·Q_n ≤ (2 + hν)ⁿ·Q_0
    proj_exp    the same for the implicit Fourier–Galerkin scheme with Leray-projected force (EventH2.proj_step,
                EnstH2.Z_le_A), c = 135ι², constants independent of the truncation.
  So after the EventRegU time (where 2cQ ≤ ν³ can be reached by doubling the waiting time) the enstrophy decays at a
  rate ≈ ν/2 per unit time.

  Lean 4 core plus ns/EnstDiss, ns/EventH2 (proj_step), ns/EnstH2 (Z_le_A), ns/CFLDecay (pw_nn).
-/
import ns.EnstDiss
import ns.EventH2
import ns.CFLDecay

namespace EnstExp
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGalerkin EnstGlobal

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

theorem exp_step (ν h c : R) (Z A : Nat → R) (hν : O.nn ν) (hν0 : ν ≠ K.zero) (hh : O.nn h) (hc : O.nn c)
    (hZ : ∀ t, O.nn (Z t)) (hA : ∀ t, O.nn (A t)) (hZA : ∀ t, Le K O.toCone (Z t) (A t))
    (step : ∀ t, Le K O.toCone (Q K ν h Z A (t + 1)) (K.add (K.mul ν (Z t)) (K.mul (K.mul h c) (K.mul (A t) (Z t)))))
    (small : Le K O.toCone (K.mul (K.add c c) (Q K ν h Z A 0)) (K.mul ν (K.mul ν ν))) (t : Nat) :
    Le K O.toCone (K.mul (K.add (K.add K.one K.one) (K.add (K.mul h ν) (K.mul h ν))) (Q K ν h Z A (t + 1)))
      (K.mul (K.add (K.add K.one K.one) (K.mul h ν)) (Q K ν h Z A t)) := by
  have ds := EnstDiss.diss_step K O ν h c Z A hν hν0 hh hc hZ hA step small t
  have hhν : O.nn (K.mul h ν) := O.nn_mul _ _ hh hν
  cases ds with
  | intro s hs =>
    cases hZA t with
    | intro p hp =>
      refine ⟨K.add (K.mul (K.mul h (K.mul ν ν)) p) (K.mul (K.add K.one (K.mul h ν)) s),
        O.nn_add _ _ (O.nn_mul _ _ (O.nn_mul _ _ hh (O.nn_sq ν)) hp.1)
          (O.nn_mul _ _ (O.nn_add _ _ (RatModel.nn_one' K O.toCone) hhν) hs.1), ?_⟩
      have eA : A t = K.add (Z t) p := hp.2.symm
      -- (1 + hν)·(2Q' + hν²A + s) = (1 + hν)·2Q
      have e2 := congrArg (K.mul (K.add K.one (K.mul h ν))) hs.2
      generalize Q K ν h Z A (t + 1) = Q' at e2 ⊢
      show _ = K.mul (K.add (K.add K.one K.one) (K.mul h ν)) (K.add (K.mul ν (Z t)) (K.mul (K.mul h (K.mul ν ν)) (A t)))
      have e3 : K.mul (K.add K.one (K.mul h ν)) (K.mul (K.add K.one K.one) (Q K ν h Z A t))
          = K.mul (K.add K.one (K.mul h ν)) (K.mul (K.add K.one K.one) (K.add (K.mul ν (Z t)) (K.mul (K.mul h (K.mul ν ν)) (A t)))) := rfl
      rw [e3, eA] at e2
      rw [eA]
      calc _ = K.add (K.mul (K.add K.one (K.mul h ν)) (K.add (K.add (K.mul (K.add K.one K.one) Q') (K.mul (K.mul h (K.mul ν ν)) (K.add (Z t) p))) s)) (K.neg (K.add (K.mul (K.mul h (K.mul ν ν)) (Z t)) (K.mul (K.mul (K.mul h h) (K.mul ν (K.mul ν ν))) (K.add (Z t) p)))) := by lib_ring
        _ = K.add (K.mul (K.add K.one (K.mul h ν)) (K.mul (K.add K.one K.one) (K.add (K.mul ν (Z t)) (K.mul (K.mul h (K.mul ν ν)) (K.add (Z t) p))))) (K.neg (K.add (K.mul (K.mul h (K.mul ν ν)) (Z t)) (K.mul (K.mul (K.mul h h) (K.mul ν (K.mul ν ν))) (K.add (Z t) p)))) := by rw [e2]
        _ = _ := by lib_ring

theorem enst_exp (ν h c : R) (Z A : Nat → R) (hν : O.nn ν) (hν0 : ν ≠ K.zero) (hh : O.nn h) (hc : O.nn c)
    (hZ : ∀ t, O.nn (Z t)) (hA : ∀ t, O.nn (A t)) (hZA : ∀ t, Le K O.toCone (Z t) (A t))
    (step : ∀ t, Le K O.toCone (Q K ν h Z A (t + 1)) (K.add (K.mul ν (Z t)) (K.mul (K.mul h c) (K.mul (A t) (Z t)))))
    (small : Le K O.toCone (K.mul (K.add c c) (Q K ν h Z A 0)) (K.mul ν (K.mul ν ν))) :
    ∀ n, Le K O.toCone (K.mul (pw K (K.add (K.add K.one K.one) (K.add (K.mul h ν) (K.mul h ν))) n) (Q K ν h Z A n))
      (K.mul (pw K (K.add (K.add K.one K.one) (K.mul h ν)) n) (Q K ν h Z A 0))
  | 0 => ⟨K.zero, O.nn_zero, by show K.add (K.mul K.one _) K.zero = K.mul K.one _; lib_ring⟩
  | n + 1 => by
    have ih := enst_exp ν h c Z A hν hν0 hh hc hZ hA hZA step small n
    have hhν : O.nn (K.mul h ν) := O.nn_mul _ _ hh hν
    have two : O.nn (K.add K.one K.one) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
    have nA : O.nn (K.add (K.add K.one K.one) (K.add (K.mul h ν) (K.mul h ν))) := O.nn_add _ _ two (O.nn_add _ _ hhν hhν)
    have nB : O.nn (K.add (K.add K.one K.one) (K.mul h ν)) := O.nn_add _ _ two hhν
    have st := exp_step K O ν h c Z A hν hν0 hh hc hZ hA hZA step small n
    have m1 := le_mul_nn K O.toCone (pw K (K.add (K.add K.one K.one) (K.add (K.mul h ν) (K.mul h ν))) n) _ _
      (CFLDecay.pw_nn K O _ nA n) st
    have m2 := le_mul_nn K O.toCone (K.add (K.add K.one K.one) (K.mul h ν)) _ _ nB ih
    refine le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, ?_⟩
      (le_trans' K O.toCone _ _ _ m1 (le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, ?_⟩
        (le_trans' K O.toCone _ _ _ m2 ⟨K.zero, O.nn_zero, ?_⟩)))
    · show K.add (K.mul (K.mul (pw K (K.add (K.add K.one K.one) (K.add (K.mul h ν) (K.mul h ν))) n)
          (K.add (K.add K.one K.one) (K.add (K.mul h ν) (K.mul h ν)))) (Q K ν h Z A (n + 1))) K.zero = _
      generalize Q K ν h Z A (n + 1) = q
      generalize pw K (K.add (K.add K.one K.one) (K.add (K.mul h ν) (K.mul h ν))) n = P
      lib_ring
    · generalize Q K ν h Z A n = q
      generalize pw K (K.add (K.add K.one K.one) (K.add (K.mul h ν) (K.mul h ν))) n = P
      lib_ring
    · show K.add (K.mul (K.add (K.add K.one K.one) (K.mul h ν)) (K.mul (pw K (K.add (K.add K.one K.one) (K.mul h ν)) n) (Q K ν h Z A 0))) K.zero
        = K.mul (K.mul (pw K (K.add (K.add K.one K.one) (K.mul h ν)) n) (K.add (K.add K.one K.one) (K.mul h ν))) (Q K ν h Z A 0)
      generalize Q K ν h Z A 0 = q
      generalize pw K (K.add (K.add K.one K.one) (K.mul h ν)) n = P
      lib_ring

include mul_inv h10 in
theorem proj_exp (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1)
    (ι h ν : R) (hh : O.nn h) (hν : O.nn ν) (hν0 : ν ≠ K.zero) (a N : Nat → I → V3 R)
    (hN : ∀ t, Le K O.toCone (lsum K (fun r => dot3 K (N t r) (N t r)) l)
      (lsum K (fun r => dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)) l))
    (hs : ∀ t r, Step K h ν (wt K kz r) (a (t + 1) r) (a t r) (N t r))
    (small : Le K O.toCone (K.mul (K.add (K.mul (castN K 135) (K.mul ι ι)) (K.mul (castN K 135) (K.mul ι ι)))
      (Q K ν h (Zs K l kz a) (As K l kz a) 0)) (K.mul ν (K.mul ν ν))) (n : Nat) :
    Le K O.toCone (K.mul (pw K (K.add (K.add K.one K.one) (K.add (K.mul h ν) (K.mul h ν))) n) (Q K ν h (Zs K l kz a) (As K l kz a) n))
      (K.mul (pw K (K.add (K.add K.one K.one) (K.mul h ν)) n) (Q K ν h (Zs K l kz a) (As K l kz a) 0)) := by
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  exact enst_exp K O ν h (K.mul (castN K 135) (K.mul ι ι)) (Zs K l kz a) (As K l kz a) hν hν0 hh
    (O.nn_mul _ _ (RatModel.nn_cast K O.toCone 135) (O.nn_sq ι))
    (fun t => lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (hw r) (dot3_nn K O.toCone _)) l)
    (fun t => lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (O.nn_sq _) (dot3_nn K O.toCone _)) l)
    (fun t => EnstH2.Z_le_A K O kz h1 l (a t))
    (fun t => EventH2.proj_step K O inv mul_inv h10 l kz hd h1 M hM ι h ν hh hν a N hN hs t) small n

end Gen

end EnstExp

#print axioms EnstExp.exp_step
#print axioms EnstExp.enst_exp
#print axioms EnstExp.proj_exp
