/-
  ns/QBand.lean — T37 (goal G859c2-s6g, plan step (3)): on a Fourier band |k|² ≤ N₂ the H² quantity is controlled by the
  enstrophy, A_t ≤ N₂·Z_t (Σ|k|⁴|û|² ≤ N₂Σ|k|²|û|²), hence Q_t = νZ_t + hν²A_t ≤ (ν + hν²N₂)·Z_t. Over an ordered ring.
  This is the band (cutoff-dependent) comparison; a cutoff-uniform one is the open step.
    q_band   A_t ≤ N₂Z_t  ⇒  Q_t ≤ (ν + hν²N₂)·Z_t
  Lean 4 core plus ns/QReturn.
-/
import ns.QReturn

namespace QBand
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge CondEnstP

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)

theorem q_band (ν h N2 : R) (Z A : Nat → R) (t : Nat) (hh : O.nn h)
    (hA : Le K O.toCone (A t) (K.mul N2 (Z t))) :
    Le K O.toCone (EnstGlobal.Q K ν h Z A t) (K.mul (K.add ν (K.mul (K.mul h (K.mul ν ν)) N2)) (Z t)) := by
  have m := le_mul_nn K O.toCone (K.mul h (K.mul ν ν)) _ _ (O.nn_mul _ _ hh (O.nn_sq ν)) hA
  refine le_trans' K O.toCone _ _ _
    (le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone (K.mul ν (Z t))) m) ⟨K.zero, O.nn_zero, ?_⟩
  show K.add (K.add (K.mul ν (Z t)) (K.mul (K.mul h (K.mul ν ν)) (K.mul N2 (Z t)))) K.zero = _
  generalize Z t = z
  lib_ring

end Gen
end QBand

#print axioms QBand.q_band
