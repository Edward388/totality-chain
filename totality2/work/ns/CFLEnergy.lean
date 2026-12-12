/-
  ns/CFLEnergy.lean — T37 cycle 1215 (goal G775a): the abstract energy induction behind a global, arbitrary-data
  energy bound for the implicit-viscosity scheme under a CFL condition, over an ordered ring. Suppose that whenever
  E_k ≤ E*,
      E_{k+1} + 2c·Z_{k+1} ≤ E_k + β·Z_k          (EnergyStep with the force error absorbed by the CFL bound)
  with 0 ≤ β ≤ c and E_0 + β·Z_0 ≤ E*. Then for every n
    cfl_energy   E_n + c·Σ_{k<n} Z_{k+1} + β·Z_n ≤ E_0 + β·Z_0,
  so E_n ≤ E* for all n and the time-integrated enstrophy is bounded — the a priori bounds of Leray's weak solutions,
  for the truncated scheme and arbitrary data (no smallness), once h is small for the truncation.

  Lean 4 core plus NSChain (sumN), lib/RingTac.
-/
import ns.TimeLipN
import ns.TruncRate

namespace CFLEnergy
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin ForceBound

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)

theorem cfl_energy (E Z : Nat → R) (c β Es : R) (hβ : O.nn β) (hβc : Le K O.toCone β c) (hZ : ∀ k, O.nn (Z k))
    (hstep : ∀ k, Le K O.toCone (E k) Es →
      Le K O.toCone (K.add (E (k + 1)) (K.mul (K.add c c) (Z (k + 1)))) (K.add (E k) (K.mul β (Z k))))
    (h0 : Le K O.toCone (K.add (E 0) (K.mul β (Z 0))) Es) : ∀ n,
    Le K O.toCone (K.add (K.add (E n) (K.mul c (sumN K (fun k => Z (k + 1)) n))) (K.mul β (Z n)))
      (K.add (E 0) (K.mul β (Z 0)))
  | 0 => ⟨K.zero, O.nn_zero, by show K.add (K.add (K.add (E 0) (K.mul c K.zero)) (K.mul β (Z 0))) K.zero = _; lib_ring⟩
  | n + 1 => by
    have ih := cfl_energy E Z c β Es hβ hβc hZ hstep h0 n
    -- E_n ≤ E* from the induction hypothesis
    have hEn : Le K O.toCone (E n) Es := by
      refine le_trans' K O.toCone _ _ _ ⟨K.add (K.mul c (sumN K (fun k => Z (k + 1)) n)) (K.mul β (Z n)), ?_, ?_⟩ (le_trans' K O.toCone _ _ _ ih h0)
      · have hc : O.nn c := TruncRate.nn_of_le K O _ _ hβ hβc
        have hs : O.nn (sumN K (fun k => Z (k + 1)) n) := NSChain.sumN_nn K O.toCone (fun k => Z (k + 1)) (fun k => hZ (k + 1)) n
        exact O.nn_add _ _ (O.nn_mul _ _ hc hs) (O.nn_mul _ _ hβ (hZ n))
      · lib_ring
    have st := hstep n hEn
    -- (β − c)·Z_{n+1} ≤ 0
    cases hβc with
    | intro d hd =>
      -- c = β + d
      have ec : c = K.add β d := hd.2.symm
      refine le_trans' K O.toCone _ _ _ ⟨K.mul d (Z (n + 1)), O.nn_mul _ _ hd.1 (hZ (n + 1)), ?_⟩
        (le_trans' K O.toCone _ _ _ (le_add' K O.toCone _ _ _ _ st (le_refl' K O.toCone (K.mul c (sumN K (fun k => Z (k + 1)) n)))) ?_)
      · show K.add (K.add (K.add (E (n + 1)) (K.mul c (K.add (sumN K (fun k => Z (k + 1)) n) (Z (n + 1))))) (K.mul β (Z (n + 1)))) (K.mul d (Z (n + 1)))
          = K.add (K.add (E (n + 1)) (K.mul (K.add c c) (Z (n + 1)))) (K.mul c (sumN K (fun k => Z (k + 1)) n))
        rw [ec]; lib_ring
      · refine le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, ?_⟩ ih
        lib_ring

end Gen

end CFLEnergy

#print axioms CFLEnergy.cfl_energy
