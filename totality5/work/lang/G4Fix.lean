/-
  lang/G4Fix — T43, cycle 364: τ has no fixed point on E ∪ {O} for 11a when p ≠ 11, and τ preserves E ∪ {O} (G4, part 9).

    fixed_alg    x ≠ 0, ix = 1, τ(x, y) = (x, y), (x, y) ∈ E ⟹ 11 = 0
                 (−y/x² = x gives y = −x³; then y(2y + 1) = 0, x² = −y² − 2y, x(y + 2) = 1, so 4x² = 3, 3x = 2 and
                  11 = −9(4x² − 3) + 4(3x + 2)(3x − 2))
    no_fix       τP ≠ P for P ∈ E ∪ {O}
    onE, onE_tau the indicator of E ∪ {O} is τ-invariant
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.G4Map

namespace G4Fix

open FTAChain ZMod YMChain FiniteRecChain QChar ConicSum PencilClosed G4Trans G4Step G4Gen G4Map
open FiniteRecChain (ite_pos' ite_neg')

variable (m : Nat)

def eleven : Zp (2 * m + 1 + 1) := (ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).one))))))))))

theorem fixed_alg (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (x y i : Zp (2 * m + 1 + 1)) (hx : x ≠ (ring (2 * m + 1 + 1)).zero) (ei : (ring (2 * m + 1 + 1)).mul i x = (ring (2 * m + 1 + 1)).one)
    (fx : (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul y ((ring (2 * m + 1 + 1)).mul i i)) = x) (fy : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul y y) ((ring (2 * m + 1 + 1)).mul i ((ring (2 * m + 1 + 1)).mul i i))) ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) = y)
    (hc : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul y y) y = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul x x))) : eleven m = (ring (2 * m + 1 + 1)).zero := by
  have gi : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (i) (x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).one)) = (ring (2 * m + 1 + 1)).zero := by rw [ei]; lib_ring
  have gX : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (y) ((ring (2 * m + 1 + 1)).mul (i) (i)))) ((ring (2 * m + 1 + 1)).neg (x)) = (ring (2 * m + 1 + 1)).zero := by rw [fx]; lib_ring
  have gY : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (y) (y)) ((ring (2 * m + 1 + 1)).mul (i) ((ring (2 * m + 1 + 1)).mul (i) (i)))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).one))) ((ring (2 * m + 1 + 1)).neg (y)) = (ring (2 * m + 1 + 1)).zero := by rw [fy]; lib_ring
  have gc : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (y) (y)) (y)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (x) ((ring (2 * m + 1 + 1)).mul (x) (x))))) ((ring (2 * m + 1 + 1)).mul (x) (x)) = (ring (2 * m + 1 + 1)).zero := by rw [hc]; lib_ring
  have g1 : (ring (2 * m + 1 + 1)).add (y) ((ring (2 * m + 1 + 1)).mul (x) ((ring (2 * m + 1 + 1)).mul (x) (x))) = (ring (2 * m + 1 + 1)).zero := by
    calc (ring (2 * m + 1 + 1)).add (y) ((ring (2 * m + 1 + 1)).mul (x) ((ring (2 * m + 1 + 1)).mul (x) (x))) = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (y) ((ring (2 * m + 1 + 1)).mul (i) (i)))) ((ring (2 * m + 1 + 1)).neg (x))))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul y ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (i) (x)) ((ring (2 * m + 1 + 1)).one))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (i) (x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).one))))) := by lib_ring
      _ = (ring (2 * m + 1 + 1)).zero := by rw [gX, gi]; lib_ring
  have g2 : (ring (2 * m + 1 + 1)).mul (y) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).one)) (y)) ((ring (2 * m + 1 + 1)).one)) = (ring (2 * m + 1 + 1)).zero := by
    calc (ring (2 * m + 1 + 1)).mul (y) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).one)) (y)) ((ring (2 * m + 1 + 1)).one)) = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (y) (y)) ((ring (2 * m + 1 + 1)).mul (i) ((ring (2 * m + 1 + 1)).mul (i) (i)))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).one))) ((ring (2 * m + 1 + 1)).neg (y)))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one y) ((ring (2 * m + 1 + 1)).add (y) ((ring (2 * m + 1 + 1)).mul (x) ((ring (2 * m + 1 + 1)).mul (x) (x))))))
          ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul y y) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (i) (x)) ((ring (2 * m + 1 + 1)).mul (i) (x))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (i) (x)) ((ring (2 * m + 1 + 1)).one))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (i) (x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).one)))))) := by lib_ring
      _ = (ring (2 * m + 1 + 1)).zero := by rw [gY, g1, gi]; lib_ring
  have hy : y ≠ (ring (2 * m + 1 + 1)).zero := fun e => hx (by
    rw [e] at g1
    rcases mul_eq_zero m hpr _ _ (show (ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul x x) = (ring (2 * m + 1 + 1)).zero by rw [← g1]; lib_ring) with h | h
    · exact h
    · rcases mul_eq_zero m hpr _ _ h with h' | h'
      · exact h'
      · exact h')
  have g2y : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).one)) (y)) ((ring (2 * m + 1 + 1)).one) = (ring (2 * m + 1 + 1)).zero := by
    rcases mul_eq_zero m hpr _ _ g2 with h | h
    · exact absurd h hy
    · exact h
  have g3 : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (x) (x)) ((ring (2 * m + 1 + 1)).mul (y) (y))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).one)) (y)) = (ring (2 * m + 1 + 1)).zero := by
    calc (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (x) (x)) ((ring (2 * m + 1 + 1)).mul (y) (y))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).one)) (y)) = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (y) (y)) (y)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (x) ((ring (2 * m + 1 + 1)).mul (x) (x))))) ((ring (2 * m + 1 + 1)).mul (x) (x))) ((ring (2 * m + 1 + 1)).add (y) ((ring (2 * m + 1 + 1)).mul (x) ((ring (2 * m + 1 + 1)).mul (x) (x)))) := by lib_ring
      _ = (ring (2 * m + 1 + 1)).zero := by rw [gc, g1]; lib_ring
  have g4 : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (x) ((ring (2 * m + 1 + 1)).add (y) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).one)))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).one)) = (ring (2 * m + 1 + 1)).zero := by
    have h : (ring (2 * m + 1 + 1)).mul y ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (x) ((ring (2 * m + 1 + 1)).add (y) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).one)))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).one))) = (ring (2 * m + 1 + 1)).zero := by
      calc (ring (2 * m + 1 + 1)).mul y ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (x) ((ring (2 * m + 1 + 1)).add (y) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).one)))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).one))) = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (x) (x)) ((ring (2 * m + 1 + 1)).mul (y) (y))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).one)) (y)))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add (y) ((ring (2 * m + 1 + 1)).mul (x) ((ring (2 * m + 1 + 1)).mul (x) (x))))) := by lib_ring
        _ = (ring (2 * m + 1 + 1)).zero := by rw [g3, g1]; lib_ring
    rcases mul_eq_zero m hpr _ _ h with h' | h'
    · exact absurd h' hy
    · exact h'
  have gA : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).one)))) ((ring (2 * m + 1 + 1)).mul (x) (x))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).one)))) = (ring (2 * m + 1 + 1)).zero := by
    calc (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).one)))) ((ring (2 * m + 1 + 1)).mul (x) (x))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).one)))) = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).one)))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (x) (x)) ((ring (2 * m + 1 + 1)).mul (y) (y))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).one)) (y)))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).one)) (y)) ((ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).one)) (y)) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).one)))))) := by lib_ring
      _ = (ring (2 * m + 1 + 1)).zero := by rw [g3, g2y]; lib_ring
  have gB : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).one))) (x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).one))) = (ring (2 * m + 1 + 1)).zero := by
    calc (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).one))) (x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).one))) = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (x) ((ring (2 * m + 1 + 1)).add (y) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).one)))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).one)))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).one)) (y)) ((ring (2 * m + 1 + 1)).one)))) := by lib_ring
      _ = (ring (2 * m + 1 + 1)).zero := by rw [g4, g2y]; lib_ring
  calc eleven m = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).one))))))))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).one)))) ((ring (2 * m + 1 + 1)).mul (x) (x))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).one))))))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).one)))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).one))) (x)) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).one))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).one))) (x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).one)))))) := by
        unfold eleven; lib_ring
    _ = (ring (2 * m + 1 + 1)).zero := by rw [gA, gB]; lib_ring

theorem some_ne_none' (u : Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1)) : (some u : Option (Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1))) ≠ none :=
  fun h => by cases h

/-- **No fixed points** of τ on E ∪ {O} when p ≠ 11. -/
theorem no_fix (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (h11 : eleven m ≠ (ring (2 * m + 1 + 1)).zero) (x y : Zp (2 * m + 1 + 1)) (hc : cE m x y) :
    tau m (some (x, y)) ≠ some (x, y) := fun e => by
  by_cases h0 : x = (ring (2 * m + 1 + 1)).zero
  · have hc' := hc
    unfold cE at hc'
    rw [tau_some, ite_pos' _ _ hc', ite_pos' _ _ h0] at e
    by_cases hy : y = (ring (2 * m + 1 + 1)).zero
    · rw [ite_pos' _ _ hy] at e
      exact one_ne m ((congrArg Prod.fst (Option.some.inj e)).trans h0)
    · rw [ite_neg' _ _ hy] at e
      exact some_ne_none' m _ e.symm
  · rw [tau_gen m x y hc h0] at e
    have e' := Option.some.inj e
    have fx : tx m x y = x := congrArg Prod.fst e'
    have fy : ty m x y = y := congrArg Prod.snd e'
    unfold tx at fx; unfold ty at fy
    exact h11 (fixed_alg m hpr x y (iv m x) h0 (iv_mul_self m hpr x h0) fx fy hc)

theorem no_fix_O : tau m none ≠ none := fun h => by cases h

def onE : Option (Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1)) → Int
  | none => 1
  | some p => if (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul p.2 p.2) p.2 = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul p.1 ((ring (2 * m + 1 + 1)).mul p.1 p.1)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul p.1 p.1)) then 1 else 0

theorem onE_on (x y : Zp (2 * m + 1 + 1)) (hc : cE m x y) : onE m (some (x, y)) = 1 := by
  unfold cE at hc; show (if _ then _ else _) = _; rw [ite_pos' _ _ hc]

theorem onE_off (x y : Zp (2 * m + 1 + 1)) (hc : ¬ cE m x y) : onE m (some (x, y)) = 0 := by
  unfold cE at hc; show (if _ then _ else _) = _; rw [ite_neg' _ _ hc]

/-- **τ preserves E ∪ {O}.** -/
theorem onE_tau (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (P : Option (Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1))) : onE m (tau m P) = onE m P := by
  cases P with
  | none => rw [tau_O]; exact onE_on m _ _ (by unfold cE; lib_ring)
  | some p =>
    obtain ⟨x, y⟩ := p
    by_cases hc : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul y y) y = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul x x))
    · rw [onE_on m x y hc]
      by_cases h0 : x = (ring (2 * m + 1 + 1)).zero
      · rw [tau_some, ite_pos' _ _ hc, ite_pos' _ _ h0]
        by_cases hy : y = (ring (2 * m + 1 + 1)).zero
        · rw [ite_pos' _ _ hy]; exact onE_on m _ _ (by unfold cE; lib_ring)
        · rw [ite_neg' _ _ hy]; rfl
      · rw [tau_gen m x y hc h0]; exact onE_on m _ _ (on_tx m hpr x y hc h0)
    · rw [tau_off m x y hc]

/-- H = 0 at the fixed points of τ. -/
theorem onE_fix (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (h11 : eleven m ≠ (ring (2 * m + 1 + 1)).zero) (P : Option (Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1))) (h : tau m P = P) :
    onE m P = 0 := by
  cases P with
  | none => exact absurd h (no_fix_O m)
  | some p =>
    obtain ⟨x, y⟩ := p
    by_cases hc : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul y y) y = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul x x))
    · exact absurd h (no_fix m hpr h11 x y hc)
    · exact onE_off m x y hc

end G4Fix

#print axioms G4Fix.fixed_alg
#print axioms G4Fix.some_ne_none'
#print axioms G4Fix.no_fix
#print axioms G4Fix.no_fix_O
#print axioms G4Fix.onE_on
#print axioms G4Fix.onE_off
#print axioms G4Fix.onE_tau
#print axioms G4Fix.onE_fix
