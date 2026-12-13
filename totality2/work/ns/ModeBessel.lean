/-
  ns/ModeBessel.lean — T37 goal NS-CN1c-9e4i (Bessel inequality at one mode, the hypothesis hPar of
  ns/GridStepE in the orthogonal basis with squared norms >= 1): for rational 3-vectors with u ⟂ k and k ⟂ e,
  |k|² >= 1 and |e|² >= 1,
      |u|² <= (u · e)² + (u · (k × e))².
  From the Gram identity (no division)
      |k|²|e|²|u|² = |e|²(u·k)² + |k|²(u·e)² + det(k, e, u)² + (k·e)(|u|²(k·e) − 2(u·e)(u·k)),
  so with u·k = k·e = 0, |k|²|e|²((u·e)² + det² − |u|²) = |k|²(|e|² − 1)(u·e)² + (|k|²|e|² − 1) det² >= 0,
  and |k|²|e|² >= 1 is cancelled (hodge/LoClamp.cancel_pos). For the cross basis e = k × a (ns/CrossBasis),
  k × e is the second basis vector.
    nn_eq, gram, mode_bessel
  Lean 4 core plus hodge/LoClamp. Proofs by hand.
-/
import hodge.LoClamp

namespace ModeBessel
open LibRat LibRing LoClamp

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem nn_eq (x y : Q) (e : x = y) (h : ratPos.nn y) : ratPos.nn x := by
  rw [e]
  exact h

theorem gram (k1 k2 k3 e1 e2 e3 u1 u2 u3 : Q) :
    M (M (A (A (M k1 k1) (M k2 k2)) (M k3 k3)) (A (A (M e1 e1) (M e2 e2)) (M e3 e3))) (A (A (M u1 u1) (M u2 u2)) (M u3 u3))
      = A (A (A (M (A (A (M e1 e1) (M e2 e2)) (M e3 e3)) (M (A (A (M u1 k1) (M u2 k2)) (M u3 k3)) (A (A (M u1 k1) (M u2 k2)) (M u3 k3)))) (M (A (A (M k1 k1) (M k2 k2)) (M k3 k3)) (M (A (A (M u1 e1) (M u2 e2)) (M u3 e3)) (A (A (M u1 e1) (M u2 e2)) (M u3 e3))))) (M (A (A (M u1 (A (M k2 e3) (N (M k3 e2)))) (M u2 (A (M k3 e1) (N (M k1 e3))))) (M u3 (A (M k1 e2) (N (M k2 e1))))) (A (A (M u1 (A (M k2 e3) (N (M k3 e2)))) (M u2 (A (M k3 e1) (N (M k1 e3))))) (M u3 (A (M k1 e2) (N (M k2 e1)))))))
          (M (A (A (M k1 e1) (M k2 e2)) (M k3 e3)) (A (M (A (A (M u1 u1) (M u2 u2)) (M u3 u3)) (A (A (M k1 e1) (M k2 e2)) (M k3 e3))) (N (M (A ratR.one ratR.one) (M (A (A (M u1 e1) (M u2 e2)) (M u3 e3)) (A (A (M u1 k1) (M u2 k2)) (M u3 k3))))))) := by
  lib_ring

/-- **Bessel at one mode**: u ⟂ k, k ⟂ e, |k|² >= 1, |e|² >= 1 ⇒ |u|² <= (u·e)² + (u·(k × e))². -/
theorem mode_bessel (k1 k2 k3 e1 e2 e3 u1 u2 u3 : Q)
    (hu : (A (A (M u1 k1) (M u2 k2)) (M u3 k3)) = ratR.zero) (he : (A (A (M k1 e1) (M k2 e2)) (M k3 e3)) = ratR.zero)
    (hK : ratPos.nn (A (A (A (M k1 k1) (M k2 k2)) (M k3 k3)) (N ratR.one))) (hE : ratPos.nn (A (A (A (M e1 e1) (M e2 e2)) (M e3 e3)) (N ratR.one))) :
    ratPos.nn (A (A (M (A (A (M u1 e1) (M u2 e2)) (M u3 e3)) (A (A (M u1 e1) (M u2 e2)) (M u3 e3))) (M (A (A (M u1 (A (M k2 e3) (N (M k3 e2)))) (M u2 (A (M k3 e1) (N (M k1 e3))))) (M u3 (A (M k1 e2) (N (M k2 e1))))) (A (A (M u1 (A (M k2 e3) (N (M k3 e2)))) (M u2 (A (M k3 e1) (N (M k1 e3))))) (M u3 (A (M k1 e2) (N (M k2 e1))))))) (N (A (A (M u1 u1) (M u2 u2)) (M u3 u3)))) := by
  have e0 := gram k1 k2 k3 e1 e2 e3 u1 u2 u3
  generalize (A (A (M u1 k1) (M u2 k2)) (M u3 k3)) = uk at e0 hu
  generalize (A (A (M k1 e1) (M k2 e2)) (M k3 e3)) = ke at e0 he
  subst hu he
  generalize (A (A (M u1 (A (M k2 e3) (N (M k3 e2)))) (M u2 (A (M k3 e1) (N (M k1 e3))))) (M u3 (A (M k1 e2) (N (M k2 e1))))) = dt at e0 ⊢
  generalize (A (A (M u1 e1) (M u2 e2)) (M u3 e3)) = ue at e0 ⊢
  generalize (A (A (M u1 u1) (M u2 u2)) (M u3 u3)) = uu at e0 ⊢
  generalize (A (A (M k1 k1) (M k2 k2)) (M k3 k3)) = kk at e0 hK
  generalize (A (A (M e1 e1) (M e2 e2)) (M e3 e3)) = ee at e0 hE
  have hk : ratPos.nn kk := nn_eq _ (A (A kk (N ratR.one)) ratR.one) (by lib_ring) (ratPos.nn_add _ _ hK ⟨1, rfl⟩)
  have he' : ratPos.nn ee := nn_eq _ (A (A ee (N ratR.one)) ratR.one) (by lib_ring) (ratPos.nn_add _ _ hE ⟨1, rfl⟩)
  have hKE : ratPos.nn (A (M kk ee) (N ratR.one)) :=
    nn_eq _ (A (M (A kk (N ratR.one)) ee) (A ee (N ratR.one))) (by lib_ring)
      (ratPos.nn_add _ _ (ratPos.nn_mul _ _ hK he') hE)
  have hz : M kk ee ≠ zeroQ := by
    intro h0
    rw [h0] at hKE
    obtain ⟨j, hj⟩ := hKE
    have h2 : Int.negSucc 0 = Int.ofNat j := hj
    exact Int.noConfusion h2
  apply cancel_pos (M kk ee) _ (nn_eq _ (A (A (M kk ee) (N ratR.one)) ratR.one) (by lib_ring)
    (ratPos.nn_add _ _ hKE ⟨1, rfl⟩)) hz
  have e1 : M (M kk ee) (A (A (M ue ue) (M dt dt)) (N uu))
      = A (A (M (M kk ee) (M ue ue)) (M (M kk ee) (M dt dt))) (N (M (M kk ee) uu)) := by lib_ring
  rw [e1, e0]
  exact nn_eq _ (A (M (M kk (A ee (N ratR.one))) (M ue ue)) (M (A (M kk ee) (N ratR.one)) (M dt dt))) (by lib_ring)
    (ratPos.nn_add _ _ (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ hk hE) (ratPos.nn_sq ue))
      (ratPos.nn_mul _ _ hKE (ratPos.nn_sq dt)))

end ModeBessel

#print axioms ModeBessel.nn_eq
#print axioms ModeBessel.gram
#print axioms ModeBessel.mode_bessel
