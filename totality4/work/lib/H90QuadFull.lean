/-
  lib/H90QuadFull.lean — T46 shared library: Hilbert 90 for the Frobenius, complete in degree 2 (characteristic p).
    h90_of_theta    N_e(z) = 1, θ^(p^e) = θ and b = b_θ (lib/H90Witness) invertible ⇒ z = b · t^p  (t = b⁻¹)
    h90_quad_full   nonzero elements invertible, θ0^(p²) = θ0 ≠ θ0^p, N_2(z) = 1
                    ⇒ ∃ b t, b t = 1 ∧ z = b · t^p
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AddH90Coprime

namespace LibH90QuadFull
open DetChain LibRing LibNormFp LibH90Witness

variable {R : Type} [DecidableEq R] (K : CRing R) (k : Nat) (hp : LibZp.Prime1 k) (hc : castN K (k + 1) = K.zero)

omit [DecidableEq R] in
include hp hc in
theorem h90_of_theta (z θ t : R) (e : Nat) (hN : nrmF K k z e = K.one) (hθ : pw K θ ((k + 1) ^ e) = θ)
    (ht : K.mul (bW K k z θ e) t = K.one) : z = K.mul (bW K k z θ e) (pw K t (k + 1)) :=
  LibH90Unit.h90_unit K k z _ t (h90_gen K k hp hc z θ e hN hθ) ht

omit [DecidableEq R] in
theorem bW2 (z θ : R) : bW K k z θ 2 = K.add θ (K.mul z (pw K θ (k + 1))) := by
  show K.add (K.add K.zero (K.mul K.one (pw K θ ((k + 1) ^ 0)))) (K.mul (K.mul z (pw K K.one (k + 1))) (pw K θ ((k + 1) ^ 1))) = _
  rw [LibNegOneSq.pw_one_n, show (k + 1) ^ 0 = 1 from rfl, LibPtFrobRoot.pw_one, show (k + 1) ^ 1 = k + 1 by lib_nat]
  generalize pw K θ (k + 1) = u; lib_ring

include hp hc in
/-- **Hilbert 90, degree 2: every z of norm 1 is b / σ(b).** -/
theorem h90_quad_full (hinv : ∀ x : R, x ≠ K.zero → ∃ y, K.mul x y = K.one)
    (θ0 : R) (hθ0 : pw K (pw K θ0 (k + 1)) (k + 1) = θ0) (hθ0' : pw K θ0 (k + 1) ≠ θ0)
    (z : R) (hN : nrmF K k z 2 = K.one) :
    ∃ b t : R, K.mul b t = K.one ∧ z = K.mul b (pw K t (k + 1)) := by
  have p2 : ∀ x : R, pw K (pw K x (k + 1)) (k + 1) = pw K x ((k + 1) ^ 2) := fun x => by
    rw [← LibEuler.pw_mul_r, show (k + 1) * (k + 1) = (k + 1) ^ 2 by lib_nat]
  have fin : ∀ θ : R, pw K θ ((k + 1) ^ 2) = θ → bW K k z θ 2 ≠ K.zero →
      ∃ b t : R, K.mul b t = K.one ∧ z = K.mul b (pw K t (k + 1)) := fun θ hθ hb =>
    match hinv _ hb with
    | ⟨t, ht⟩ => ⟨_, t, ht, h90_of_theta K k hp hc z θ t 2 hN hθ ht⟩
  match decEq (K.add K.one z) K.zero with
  | isTrue hz =>
    have hzn : z = K.neg K.one := by
      calc z = K.add (K.add K.one z) (K.neg K.one) := by lib_ring
        _ = K.neg K.one := by rw [hz]; lib_ring
    refine fin θ0 (by rw [← p2]; exact hθ0) ?_
    rw [bW2, hzn]; intro h0; apply hθ0'
    calc pw K θ0 (k + 1) = K.add θ0 (K.neg (K.add θ0 (K.mul (K.neg K.one) (pw K θ0 (k + 1))))) := by
          generalize pw K θ0 (k + 1) = u; lib_ring
      _ = θ0 := by rw [h0]; lib_ring
  | isFalse hz =>
    refine fin K.one (LibNegOneSq.pw_one_n K _) ?_
    rw [bW2, LibNegOneSq.pw_one_n]; intro h0; apply hz
    rw [← h0]; lib_ring

end LibH90QuadFull

#print axioms LibH90QuadFull.h90_of_theta
#print axioms LibH90QuadFull.bW2
#print axioms LibH90QuadFull.h90_quad_full
