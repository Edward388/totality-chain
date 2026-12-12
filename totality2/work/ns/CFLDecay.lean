/-
  ns/CFLDecay.lean — T37 cycle 1311 (goal G787a): exponential decay of the CFL Lyapunov functional, over an ordered
  ring. With V_k = E_k + β·Z_k, suppose for every k
      E_{k+1} + 2c·Z_{k+1} ≤ E_k + β·Z_k      (CFLStep, once E_k ≤ E* is known from CFLGlobal)
      E_k ≤ Z_k                                (Poincaré: every mode has |k| ≥ 1)
  with 0 ≤ β ≤ c. Then
    decay_step   (1 + β + c)·V_{k+1} ≤ (1 + β)·V_k
    cfl_decay    (1 + β + c)ⁿ·V_n ≤ (1 + β)ⁿ·V_0,
  so for arbitrary data and fixed truncation the discrete energy decays geometrically, at the rate
  (1 + β)/(1 + β + hν) per step (c = hν).

  Lean 4 core plus ns/CFLEnergy (Le API, TruncRate.nn_of_le), lib/RingTac.
-/
import ns.CFLEnergy

namespace CFLDecay
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin ForceBound

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)

theorem decay_step (E E' Z Z' c β : R) (hβ : O.nn β) (hβc : Le K O.toCone β c) (hZ' : O.nn Z')
    (hP : Le K O.toCone E' Z')
    (hs : Le K O.toCone (K.add E' (K.mul (K.add c c) Z')) (K.add E (K.mul β Z))) :
    Le K O.toCone (K.mul (K.add (K.add K.one β) c) (K.add E' (K.mul β Z')))
      (K.mul (K.add K.one β) (K.add E (K.mul β Z))) := by
  have one : O.nn (K.add K.one β) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) hβ
  have hc : O.nn c := TruncRate.nn_of_le K O _ _ hβ hβc
  cases hs with
  | intro s hs =>
    cases hP with
    | intro p hp =>
      cases hβc with
      | intro d hd =>
        refine ⟨K.add (K.add (K.mul (K.add K.one β) s) (K.mul c p)) (K.mul (K.mul (K.add K.one β) d) Z'),
          O.nn_add _ _ (O.nn_add _ _ (O.nn_mul _ _ one hs.1) (O.nn_mul _ _ hc hp.1))
            (O.nn_mul _ _ (O.nn_mul _ _ one hd.1) hZ'), ?_⟩
        rw [← hs.2]
        have ez : Z' = K.add E' p := hp.2.symm
        have ec : c = K.add β d := hd.2.symm
        rw [ez, ec]
        lib_ring

theorem pw_nn (x : R) (hx : O.nn x) : ∀ n, O.nn (pw K x n)
  | 0 => RatModel.nn_one' K O.toCone
  | n + 1 => O.nn_mul _ _ (pw_nn x hx n) hx

theorem cfl_decay (E Z : Nat → R) (c β : R) (hβ : O.nn β) (hβc : Le K O.toCone β c) (hZ : ∀ k, O.nn (Z k))
    (hP : ∀ k, Le K O.toCone (E k) (Z k))
    (hstep : ∀ k, Le K O.toCone (K.add (E (k + 1)) (K.mul (K.add c c) (Z (k + 1)))) (K.add (E k) (K.mul β (Z k)))) :
    ∀ n, Le K O.toCone (K.mul (pw K (K.add (K.add K.one β) c) n) (K.add (E n) (K.mul β (Z n))))
      (K.mul (pw K (K.add K.one β) n) (K.add (E 0) (K.mul β (Z 0))))
  | 0 => ⟨K.zero, O.nn_zero, by show K.add (K.mul K.one _) K.zero = K.mul K.one _; lib_ring⟩
  | n + 1 => by
    have ih := cfl_decay E Z c β hβ hβc hZ hP hstep n
    have hc : O.nn c := TruncRate.nn_of_le K O _ _ hβ hβc
    have nA : O.nn (K.add (K.add K.one β) c) := O.nn_add _ _ (O.nn_add _ _ (RatModel.nn_one' K O.toCone) hβ) hc
    have nB : O.nn (K.add K.one β) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) hβ
    have st := decay_step K O (E n) (E (n + 1)) (Z n) (Z (n + 1)) c β hβ hβc (hZ (n + 1)) (hP (n + 1)) (hstep n)
    have m1 := le_mul_nn K O.toCone (pw K (K.add (K.add K.one β) c) n) _ _ (pw_nn K O _ nA n) st
    have m2 := le_mul_nn K O.toCone (K.add K.one β) _ _ nB ih
    refine le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, ?_⟩
      (le_trans' K O.toCone _ _ _ m1 (le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, ?_⟩
        (le_trans' K O.toCone _ _ _ m2 ⟨K.zero, O.nn_zero, ?_⟩)))
    · show K.add (K.mul (K.mul (pw K (K.add (K.add K.one β) c) n) (K.add (K.add K.one β) c)) _) K.zero = _
      lib_ring
    · show K.add (K.mul (pw K (K.add (K.add K.one β) c) n) (K.mul (K.add K.one β) (K.add (E n) (K.mul β (Z n))))) K.zero
        = K.mul (K.add K.one β) (K.mul (pw K (K.add (K.add K.one β) c) n) (K.add (E n) (K.mul β (Z n))))
      lib_ring
    · show K.add (K.mul (K.add K.one β) (K.mul (pw K (K.add K.one β) n) (K.add (E 0) (K.mul β (Z 0))))) K.zero
        = K.mul (K.mul (pw K (K.add K.one β) n) (K.add K.one β)) (K.add (E 0) (K.mul β (Z 0)))
      lib_ring

end Gen

end CFLDecay

#print axioms CFLDecay.decay_step
#print axioms CFLDecay.pw_nn
#print axioms CFLDecay.cfl_decay
