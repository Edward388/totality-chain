/-
  ns/CFLRate.lean — T37 cycle 1315 (goal G788 — done): a decay rate independent of β, over an ordered field.
  With V_k = E_k + β·Z_k, the CFL step E_{k+1} + 2c·Z_{k+1} ≤ E_k + β·Z_k, Poincaré E ≤ Z and 0 ≤ β ≤ c, β ≤ 1:
    rate_step         (2 + c)·V_{k+1} ≤ 2·V_k          (witness 2s + c·p + Z'(β(1−β) + (c−β)(3−β)))
    cfl_rate          (2 + c)ⁿ·V_n ≤ 2ⁿ·V_0
    cfl_rate_global   for the implicit Fourier–Galerkin scheme under the cfl_global hypotheses and hν ≤ 1:
                      (2 + hν)ⁿ·V_n ≤ 2ⁿ·V_0,
  i.e. V(t) ≤ (1 + hν/2)^{−t/h}·V(0) → e^{−νt/2}·V(0): every datum, fixed truncation, rate ν/2 per unit time.

  Lean 4 core plus ns/CFLDecayG (poincare, cfl_global, cfl_step), ns/CFLDecay (pw_nn), lib/RingTac.
-/
import ns.CFLDecayG

namespace CFLRate
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGalerkin CFLStep CFLGlobal CFLDecay CFLDecayG

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

theorem rate_step (E E' Z Z' c β : R) (hβ : O.nn β) (hβc : Le K O.toCone β c) (hβ1 : Le K O.toCone β K.one)
    (hZ' : O.nn Z') (hP : Le K O.toCone E' Z')
    (hs : Le K O.toCone (K.add E' (K.mul (K.add c c) Z')) (K.add E (K.mul β Z))) :
    Le K O.toCone (K.mul (K.add (K.add K.one K.one) c) (K.add E' (K.mul β Z')))
      (K.mul (K.add K.one K.one) (K.add E (K.mul β Z))) := by
  have hc : O.nn c := TruncRate.nn_of_le K O _ _ hβ hβc
  have two : O.nn (K.add K.one K.one) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
  cases hs with
  | intro s hs =>
    cases hP with
    | intro p hp =>
      cases hβc with
      | intro d hd =>
        cases hβ1 with
        | intro b hb =>
          refine ⟨K.add (K.add (K.mul (K.add K.one K.one) s) (K.mul c p))
              (K.mul Z' (K.add (K.mul β b) (K.mul d (K.add (K.add K.one K.one) b)))),
            O.nn_add _ _ (O.nn_add _ _ (O.nn_mul _ _ two hs.1) (O.nn_mul _ _ hc hp.1))
              (O.nn_mul _ _ hZ' (O.nn_add _ _ (O.nn_mul _ _ hβ hb.1) (O.nn_mul _ _ hd.1 (O.nn_add _ _ two hb.1)))), ?_⟩
          rw [← hs.2]
          have ez : Z' = K.add E' p := hp.2.symm
          have ec : c = K.add β d := hd.2.symm
          have eb : K.add β b = K.one := hb.2
          rw [ez, ec]
          -- the defect equals Z'·c·(β + b − 1), which vanishes since β + b = 1
          calc _ = K.add (K.mul (K.add (K.add K.one K.one) (K.add β d)) (K.add E' (K.mul β (K.add E' p))))
                (K.add (K.add (K.mul (K.add K.one K.one) s) (K.mul (K.add β d) p))
                  (K.mul (K.add E' p) (K.add (K.mul β b) (K.mul d (K.add (K.add K.one K.one) b))))) := rfl
            _ = K.add (K.mul (K.add K.one K.one) (K.add (K.add E' (K.mul (K.add (K.add β d) (K.add β d)) (K.add E' p))) s))
                (K.mul (K.mul (K.add E' p) (K.add β d)) (K.add (K.add β b) (K.neg K.one))) := by lib_ring
            _ = _ := by rw [eb]; lib_ring

theorem cfl_rate (E Z : Nat → R) (c β : R) (hβ : O.nn β) (hβc : Le K O.toCone β c) (hβ1 : Le K O.toCone β K.one)
    (hZ : ∀ k, O.nn (Z k)) (hP : ∀ k, Le K O.toCone (E k) (Z k))
    (hstep : ∀ k, Le K O.toCone (K.add (E (k + 1)) (K.mul (K.add c c) (Z (k + 1)))) (K.add (E k) (K.mul β (Z k)))) :
    ∀ n, Le K O.toCone (K.mul (pw K (K.add (K.add K.one K.one) c) n) (K.add (E n) (K.mul β (Z n))))
      (K.mul (pw K (K.add K.one K.one) n) (K.add (E 0) (K.mul β (Z 0))))
  | 0 => ⟨K.zero, O.nn_zero, by show K.add (K.mul K.one _) K.zero = K.mul K.one _; lib_ring⟩
  | n + 1 => by
    have ih := cfl_rate E Z c β hβ hβc hβ1 hZ hP hstep n
    have hc : O.nn c := TruncRate.nn_of_le K O _ _ hβ hβc
    have two : O.nn (K.add K.one K.one) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
    have nA : O.nn (K.add (K.add K.one K.one) c) := O.nn_add _ _ two hc
    have st := rate_step K O (E n) (E (n + 1)) (Z n) (Z (n + 1)) c β hβ hβc hβ1 (hZ (n + 1)) (hP (n + 1)) (hstep n)
    have m1 := le_mul_nn K O.toCone (pw K (K.add (K.add K.one K.one) c) n) _ _ (pw_nn K O _ nA n) st
    have m2 := le_mul_nn K O.toCone (K.add K.one K.one) _ _ two ih
    refine le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, ?_⟩
      (le_trans' K O.toCone _ _ _ m1 (le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, ?_⟩
        (le_trans' K O.toCone _ _ _ m2 ⟨K.zero, O.nn_zero, ?_⟩)))
    · show K.add (K.mul (K.mul (pw K (K.add (K.add K.one K.one) c) n) (K.add (K.add K.one K.one) c)) _) K.zero = _
      lib_ring
    · show K.add (K.mul (pw K (K.add (K.add K.one K.one) c) n) (K.mul (K.add K.one K.one) (K.add (E n) (K.mul β (Z n))))) K.zero
        = K.mul (K.add K.one K.one) (K.mul (pw K (K.add (K.add K.one K.one) c) n) (K.add (E n) (K.mul β (Z n))))
      lib_ring
    · show K.add (K.mul (K.add K.one K.one) (K.mul (pw K (K.add K.one K.one) n) (K.add (E 0) (K.mul β (Z 0))))) K.zero
        = K.mul (K.mul (pw K (K.add K.one K.one) n) (K.add K.one K.one)) (K.add (E 0) (K.mul β (Z 0)))
      lib_ring

include mul_inv h10 in
theorem cfl_rate_global (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1)
    (ι h ν Es : R) (hh : O.nn h) (hν : O.nn ν) (hEs : O.nn Es) (hhν : Le K O.toCone (K.mul h ν) K.one)
    (a N : Nat → I → V3 R)
    (hs : ∀ t r, Step K h ν (wt K kz r) (a (t + 1) r) (a t r) (N t r))
    (hneut : ∀ t, lsum K (fun r => dot3 K (N t r) (a t r)) l = K.zero)
    (hP : ∀ t, Le K O.toCone (lsum K (fun r => dot3 K (N t r) (N t r)) l)
      (lsum K (fun r => dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)) l))
    (hcfl : Le K O.toCone (beta K M ι h ν Es) (K.mul h ν))
    (h0 : Le K O.toCone (K.add (lsum K (fun r => dot3 K (a 0 r) (a 0 r)) l)
      (K.mul (beta K M ι h ν Es) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a 0 r) (a 0 r))) l))) Es) (n : Nat) :
    Le K O.toCone
      (K.mul (pw K (K.add (K.add K.one K.one) (K.mul h ν)) n)
        (K.add (lsum K (fun r => dot3 K (a n r) (a n r)) l)
          (K.mul (beta K M ι h ν Es) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a n r) (a n r))) l))))
      (K.mul (pw K (K.add K.one K.one) n)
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
  have hE : ∀ t, Le K O.toCone (lsum K (fun r => dot3 K (a t r) (a t r)) l) Es := by
    intro t
    have g := cfl_global K O inv mul_inv h10 l kz hd h1 M hM ι h ν Es hh hν hEs a N hs hneut hP hcfl h0 t
    have hS : O.nn (sumN K (fun t => lsum K (fun r => K.mul (wt K kz r) (dot3 K (a (t + 1) r) (a (t + 1) r))) l) t) :=
      NSChain.sumN_nn K O.toCone _ (fun k => nZ (k + 1)) t
    refine le_trans' K O.toCone _ _ _ ⟨K.add (K.mul (K.mul h ν) (sumN K (fun t => lsum K (fun r => K.mul (wt K kz r) (dot3 K (a (t + 1) r) (a (t + 1) r))) l) t))
        (K.mul (beta K M ι h ν Es) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a t r) (a t r))) l)),
      O.nn_add _ _ (O.nn_mul _ _ hc hS) (O.nn_mul _ _ nβ (nZ t)), ?_⟩ (le_trans' K O.toCone _ _ _ g h0)
    lib_ring
  exact cfl_rate K O (fun t => lsum K (fun r => dot3 K (a t r) (a t r)) l)
    (fun t => lsum K (fun r => K.mul (wt K kz r) (dot3 K (a t r) (a t r))) l) (K.mul h ν) (beta K M ι h ν Es) nβ hcfl
    (le_trans' K O.toCone _ _ _ hcfl hhν) nZ
    (fun t => poincare K O l kz h1 (a t))
    (fun t => cfl_step K O inv mul_inv h10 l kz hd h1 M hM ι h ν Es hh hν (a (t + 1)) (a t) (N t) (hs t) (hneut t) (hP t) (hE t))
    n

end Gen

end CFLRate

#print axioms CFLRate.rate_step
#print axioms CFLRate.cfl_rate
#print axioms CFLRate.cfl_rate_global
