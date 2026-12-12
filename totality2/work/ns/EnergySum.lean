/-
  ns/EnergySum.lean — T37 cycle 1203 (goal G774): the accumulated discrete energy inequality, over any commutative ring
  with a nonnegative cone. If every step satisfies E_{k+1} + c·Z_{k+1} ≤ E_k + s_k with s_k ≤ S, then
    energy_sum   E_n + c·Σ_{k<n} Z_{k+1} ≤ E_0 + n·S.
  With EnergyStep (c = 2hν, s_k = 3h²Σ|N_k|² + 2h²ν²Σw²|a_k|², S = h²(3G + 2ν²A) from ForceNorms/EnstH2):
  E(nh) + 2ν·hΣZ ≤ E(0) + (nh)·h·(3G + 2ν²A) — the energy inequality with an O(h) error on [0, nh].

  Lean 4 core plus NSChain (sumN), lib/RingTac.
-/
import ns.TimeLipN

namespace EnergySum
open DetChain NSChain LibRing DyadicLarge FourierGalerkin ForceBound

section Gen
variable {R : Type} (K : CRing R) (P : Cone K)

theorem energy_sum (E Z s : Nat → R) (c S : R) (hstep : ∀ k, Le K P (K.add (E (k + 1)) (K.mul c (Z (k + 1)))) (K.add (E k) (s k)))
    (hs : ∀ k, Le K P (s k) S) : ∀ n,
    Le K P (K.add (E n) (K.mul c (sumN K (fun k => Z (k + 1)) n))) (K.add (E 0) (K.mul (castN K n) S))
  | 0 => ⟨K.zero, P.nn_zero, by show K.add (K.add (E 0) (K.mul c K.zero)) K.zero = K.add (E 0) (K.mul K.zero S); lib_ring⟩
  | n + 1 => by
    have ih := energy_sum E Z s c S hstep hs n
    have st := hstep n
    -- E_{n+1} + c(ΣZ_n + Z_{n+1}) ≤ E_n + s_n + cΣZ_n ≤ E_0 + nS + s_n ≤ E_0 + (n+1)S
    have a := le_add' K P _ _ _ _ st (le_refl' K P (K.mul c (sumN K (fun k => Z (k + 1)) n)))
    have b := le_add' K P _ _ _ _ ih (hs n)
    refine le_trans' K P _ _ _ ⟨K.zero, P.nn_zero, ?_⟩ (le_trans' K P _ _ _ a (le_trans' K P _ _ _ ⟨K.zero, P.nn_zero, ?_⟩
      (le_trans' K P _ _ _ b ⟨K.zero, P.nn_zero, ?_⟩)))
    · show K.add (K.add (E (n + 1)) (K.mul c (K.add (sumN K (fun k => Z (k + 1)) n) (Z (n + 1))))) K.zero = _
      lib_ring
    · lib_ring
    · show K.add (K.add (K.add (E 0) (K.mul (castN K n) S)) S) K.zero = K.add (E 0) (K.mul (K.add K.one (castN K n)) S)
      lib_ring

end Gen

end EnergySum

#print axioms EnergySum.energy_sum
